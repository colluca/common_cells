# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Admission of Lean proofs: a theorem counts only if the trusted checker accepts it.

The checker owns everything but the proof module: it regenerates the propositions from the current
sources (sv2lean, then `lean_backend`), builds them in a fresh workspace against the pinned
semantic library (SVCore) and ASIClib, and only then adds the proof module. A required theorem
is accepted when:

1. the proof module passes the static checks below (imports, forbidden commands);
2. the module compiles, with the kernel checking every declaration;
3. ASIClib's pure audit (`#asiclib_audit_pure`) finds the theorem, finds its type
   definitionally equal to the proposition, and finds only the approved axioms (`propext`,
   `Quot.sound`, `Classical.choice`) and no compiled evaluation in its dependency closure;
4. the trusted sources, and their compiled `.olean` files, are byte-identical before the
   proof module is built and after the audit, so the proof saw, and left, the propositions the
   checker generated.

What this does not do: isolate the proof module's elaboration from the machine (metaprograms
run with the user's rights; the static checks are defence in depth, not a sandbox), or replay
the declarations in an independent checker (e.g. SafeVerify). Results are sound against a
mistaken or careless proof author, not an adversarial one.
"""

import hashlib
import json
import re
import shutil
from pathlib import Path

from .report import ERROR, MISSING, PROVEN, TIMEOUT
from .util import run_cmd

# The modules a proof may import: the propositions, the generated programs, the semantics,
# ASIClib, and Lean's own standard library.
ALLOWED_IMPORTS = re.compile(r'^(Propositions|Gen(\.\S+)?|SVCore(\.\S+)?|ASIClib\.\S+|Std(\.\S+)?|'
                             r'Init(\.\S+)?)$')
# Commands a proof never needs, which run code at elaboration time or add trust.
FORBIDDEN = [
    (re.compile(r'#eval\b'), '#eval'), (re.compile(r'#exit\b'), '#exit'),
    (re.compile(r'\brun_(cmd|elab|meta|tac)\b'), 'run_cmd/run_elab/run_meta/run_tac'),
    (re.compile(r'\bimplemented_by\b'), 'implemented_by'), (re.compile(r'\bextern\b'), 'extern'),
    (re.compile(r'\bunsafe\b'), 'unsafe'), (re.compile(r'\b(builtin_)?initialize\b'), 'initialize'),
    (re.compile(r'@\[\s*(builtin_)?init\b'), '@[init]'),
    (re.compile(r'^\s*axiom\b', re.M), 'axiom'),
    (re.compile(r'\bnative_decide\b'), 'native_decide'),
    (re.compile(r'set_option\s+(debug|trust|maxRecDepth\s+\d{7,})'), 'set_option debug/trust'),
]
APPROVED_AXIOMS = ('propext', 'Quot.sound', 'Classical.choice')


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def fingerprint(paths):
    """{path: sha256} of the files `paths` that exist."""
    return {str(p): sha256(p) for p in sorted(paths, key=str) if Path(p).is_file()}


def static_check(text):
    """Problems of the proof module's source, before anything runs it."""
    problems = []
    for line in text.splitlines():
        m = re.match(r'^\s*import\s+(.*)$', line)
        if m:
            for name in m.group(1).split():
                if not ALLOWED_IMPORTS.match(name):
                    problems.append('import of {} (allowed: Propositions, Gen.*, SVCore*, '
                                    'ASIClib.*, Std*)'.format(name))
    stripped = re.sub(r'/-.*?-/', ' ', text, flags=re.S)
    stripped = re.sub(r'--[^\n]*', ' ', stripped)
    for pattern, what in FORBIDDEN:
        if pattern.search(stripped):
            problems.append('forbidden command: ' + what)
    return problems


def admit(workspace, proof, theorems, trusted, lake, timeout, env=None):
    """{theorem: result} for `theorems`, [(theorem name, proposition name)], proven in the module
    `proof` (a path), in the Lake `workspace` where the propositions are already built. `trusted`
    are the source files whose bytes must not change; their `.olean` files are fixed too."""
    workspace = Path(workspace)
    log_dir = workspace / 'admission'
    shutil.rmtree(str(log_dir), ignore_errors=True)
    log_dir.mkdir()

    def every(status, detail, evidence=None):
        return {t: {'status': status, 'detail': detail, 'evidence': evidence, 'axioms': None}
                for t, _ in theorems}
    if not Path(proof).is_file():
        return every(MISSING, 'no proof module at {}'.format(proof))
    text = Path(proof).read_text()
    problems = static_check(text)
    if problems:
        (log_dir / 'static.txt').write_text('\n'.join(problems) + '\n')
        return every(ERROR, 'proof module refused before it ran: ' + '; '.join(problems),
                     str(log_dir / 'static.txt'))
    oleans = [workspace / '.lake' / 'build' / 'lib' / 'lean' / (
        str(Path(p).relative_to(workspace).with_suffix('')) + '.olean')
        for p in trusted if _inside(p, workspace)]
    before = fingerprint(list(trusted) + oleans)
    shutil.copy(str(proof), str(workspace / 'Proofs.lean'))
    rc, out = run_cmd(lake + ['build', 'Proofs'], workspace, timeout, env)
    (log_dir / 'build.log').write_text(out)
    if rc is None:
        return every(TIMEOUT, 'the proof module did not compile within {} s'.format(timeout),
                     str(log_dir / 'build.log'))
    if rc != 0:
        errors = [l for l in out.splitlines() if 'error' in l][:5]
        return every(ERROR, 'the proof module does not compile: ' + ' | '.join(errors),
                     str(log_dir / 'build.log'))
    audit = ['import Proofs', 'import Propositions', 'import ASIClib.Audit', '']
    lines = {}
    for thm, proposition in theorems:
        lines[len(audit) + 1] = thm
        audit.append('#asiclib_audit_pure {} : {}'.format(thm, proposition))
    (workspace / 'Audit.lean').write_text('\n'.join(audit) + '\n')
    rc, out = run_cmd(lake + ['env', 'lean', '--json', 'Audit.lean'], workspace, timeout, env)
    (log_dir / 'audit.log').write_text(out)
    after = fingerprint(list(trusted) + oleans)
    if after != before:
        changed = sorted(set(before.items()) ^ set(after.items()))
        return every(ERROR, 'trusted files changed while the proof was built: {}'.format(
            sorted({p for p, _ in changed})), str(log_dir / 'audit.log'))
    if rc is None:
        return every(TIMEOUT, 'the audit did not finish within {} s'.format(timeout),
                     str(log_dir / 'audit.log'))
    verdicts = {t: [] for t, _ in theorems}
    for line in out.splitlines():
        try:
            msg = json.loads(line)
        except ValueError:
            continue
        thm = lines.get(msg.get('pos', {}).get('line'))
        if thm is not None:
            verdicts[thm].append(msg)
    results = {}
    for thm, proposition in theorems:
        msgs = verdicts[thm]
        ok = [m for m in msgs if m['severity'] == 'information' and
              m['data'].startswith('ASICLIB_AUDIT_OK ')]
        errors = [m['data'] for m in msgs if m['severity'] == 'error']
        ev = str(log_dir / 'audit.log')
        if ok and not errors:
            axioms = re.search(r'axioms=\[(.*)\]', ok[0]['data']).group(1)
            axioms = [a for a in axioms.split(',') if a]
            unapproved = [a for a in axioms if a not in APPROVED_AXIOMS]
            if unapproved or 'compiled=false' not in ok[0]['data']:
                results[thm] = {'status': ERROR, 'evidence': ev, 'axioms': axioms,
                                'detail': 'audit inconsistent: {}'.format(ok[0]['data'])}
                continue
            results[thm] = {'status': PROVEN, 'evidence': ev, 'axioms': axioms,
                            'detail': '{} proves {}; axioms {}'.format(
                                thm, proposition, axioms or 'none')}
        elif any('Unknown constant' in e or 'unknown constant' in e for e in errors):
            results[thm] = {'status': MISSING, 'evidence': ev, 'axioms': None,
                            'detail': 'the proof module has no theorem {}'.format(thm)}
        else:
            results[thm] = {'status': MISSING, 'evidence': ev, 'axioms': None,
                            'detail': 'not accepted: {}'.format(' | '.join(errors) or
                                                              'no verdict from the audit')}
    return results


def _inside(path, root):
    try:
        Path(path).relative_to(root)
        return True
    except ValueError:
        return False
