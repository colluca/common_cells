# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The `lean` backend: proofs in Lean, for every value of the parameters at once.

It binds the parameters freely: one job covers every value of the DUT's public parameters, of
their declared SV types, that satisfies the parameter-only assumptions of the canonical spec.
The scope's grid of values is not used. The models are those of `models.py`, as for every
backend, with their parameters left free.

sv2lean, a separate tool, translates each model (its top module and its role table) and the
modules it instantiates into Lean, and lowers each model's objective to a proposition; this
backend names those propositions after the obligations (`Propositions.lean`), with the
expected theorem names, builds them in a fresh workspace and admits the proofs of a checked-in
proof module (`proof_admission.py`). Nothing here, or in sv2lean, writes or chooses a proof.

    prepare: translate, build the propositions, write a scaffold and instructions; nothing is
             proven.
    prove:   the same from scratch, then admit `<scope dir>/lean_proofs/Proofs.lean`.

The model `domain` has two propositions: `domain`, its cover objective, for every legal parameter
value some input is in the domain, and `legal_nonempty`, its witness objective, some legal parameter
value has an input in the domain. Without the second, every proposition would hold trivially if
no parameter value were legal.
"""

import json
import os
import shutil
from pathlib import Path

import pygit2

from . import proof_admission
from .backends import FREE, Backend
from .report import ERROR, MISSING, PROVEN, TIMEOUT, UNSUPPORTED
from .util import DEFINES, run_cmd

PREPARE = 'prepare'


# The proposition that the witness objective of a model becomes, for the models that have one.
WITNESSES = {'domain': 'legal_nonempty'}


def theorems(model):
    """The propositions of a model, which are also the names of their theorems."""
    return [model] + ([WITNESSES[model]] if model in WITNESSES else [])


def _kind(m):
    """The kind of the objective of model `m`, besides its witness."""
    return 'cover' if m.cover else 'prove'


def _lake(cmd):
    """The Lake command `cmd`, or elan's Lake if `cmd` is the default and Lake is not on the
    PATH."""
    if cmd == ['lake'] and not shutil.which('lake'):
        elan = Path.home() / '.elan' / 'bin' / 'lake'
        if elan.is_file():
            return [str(elan)]
    return cmd


def _run(cmd, cwd, timeout, env=None):
    """`run_cmd`, with a missing tool as exit code 127."""
    try:
        return run_cmd(cmd, cwd, timeout, env)
    except FileNotFoundError as e:
        return 127, str(e)


def _base(job):
    """The directory that source locations are given relative to: the git work tree of the
    sources, if they are in one."""
    flist = Path(job.scope['flist'])
    try:
        found = pygit2.discover_repository(str(flist.parent))
        if found:
            return str(Path(found).resolve().parent if Path(found).name == '.git'
                       else Path(found).resolve())
    except Exception:  # the base only shortens locations
        pass
    return str(flist.parent)


def proof_dir(job):
    if job.proof_dir:
        return Path(job.proof_dir)
    return Path(job.scope['scope_path']).parent / 'lean_proofs'


class LeanBackend(Backend):
    name = 'lean'
    fragments = ('combinational',)
    binding = FREE

    def versions(self, sv2lean, lake, **_):
        lake = _lake(lake)
        out = {}
        rc, text = _run(sv2lean + ['--version'], '.', 60)
        out['sv2lean'] = text.strip().splitlines()[-1] if rc == 0 and text.strip() else \
            'unavailable: ' + text.strip()[-200:]
        rc, path = _run(sv2lean + ['lean-path'], '.', 60)
        if rc == 0:
            lean_dir = path.strip().splitlines()[-1]
            rc, text = _run(lake + ['env', 'lean', '--version'], lean_dir, 120)
            out['lean'] = text.strip().splitlines()[-1] if rc == 0 else 'unavailable'
            manifest = Path(lean_dir) / 'lake-manifest.json'
            if manifest.is_file():
                for pkg in json.loads(manifest.read_text()).get('packages', []):
                    out[pkg['name']] = pkg.get('rev')
        return out

    # The fragment ---------------------------------------------------------------------------

    def fragment(self, job, design):
        """sv2lean translates the DUT and the spec within its supported subset, which is
        stateless for a combinational scope."""
        out = job.workdir / 'fragment'
        rc, text = self._translate(job, out, ['--top', job.scope['dut'],
                                              '--top', job.scope['spec']])
        if rc is None:
            return {'status': TIMEOUT, 'evidence': None, 'detail': 'sv2lean timed out'}
        diag = _diagnostics(out)
        if rc != 0:
            kind = diag[0]['kind'] if diag else 'error'
            return {'status': ERROR if kind == 'input' or not diag else UNSUPPORTED,
                    'evidence': str(out / 'diagnostics.json'),
                    'detail': 'sv2lean cannot translate the designs: {}'.format(
                        _describe(diag) or text.strip()[-500:])}
        man = json.loads((out / 'manifest.json').read_text())
        state = [m['name'] for m in man['modules'] if m['sequential']]
        if state:
            return {'status': UNSUPPORTED, 'evidence': str(out / 'manifest.json'),
                    'detail': 'state in {} (only stateless combinational designs are '
                              'supported)'.format(state)}
        concurrent = ['{}: {}'.format(m['name'], p['label']) for m in man['modules']
                      for p in m['untranslated_properties']]
        if concurrent:
            return {'status': UNSUPPORTED, 'evidence': str(out / 'manifest.json'),
                    'detail': 'concurrent properties {} (only immediate ones are '
                              'translated)'.format(concurrent)}
        return {'status': PROVEN, 'evidence': str(out / 'manifest.json'),
                'detail': 'sv2lean translates {} within its subset, with every public parameter '
                          'free; immediate assertions and assumptions only'.format(
                              [m['name'] for m in man['modules']])}

    def _translate(self, job, out, args):
        cmd = job.sv2lean + ['translate', '--flist', str(job.scope['flist']), '--base',
                             _base(job), '--out', str(out)] + \
            ['-D' + d for d in DEFINES] + args
        return _run(cmd, job.workdir, job.timeout)

    # The models -----------------------------------------------------------------------------

    def prove(self, job, design, checks, proofs):
        lake = _lake(job.lake)
        models = checks + proofs
        res = {}
        todo = []
        for m in models:
            if m.independent:
                res[m.name] = {'status': UNSUPPORTED, 'evidence': None,
                               'detail': 'the independence of the domain from the outputs of the '
                                         'DUT is not checked in Lean yet'}
            else:
                todo.append(m)
        if not todo:
            return res, None
        wd = job.workdir
        tops = wd / 'models'
        shutil.rmtree(str(tops), ignore_errors=True)
        tops.mkdir(parents=True)
        files, specs = [], []
        for m in todo:
            path = tops / 'pf_{}.sv'.format(m.name)
            path.write_text(m.top)
            files += ['--file', str(path)]
            roles = [{'action': r.action, 'flavor': r.flavor, 'instance': r.instance}
                     for r in m.roles]
            specs.append({'top': 'pf_' + m.name, 'kind': _kind(m), 'roles': roles})
            if m.name in WITNESSES:
                specs.append({'top': 'pf_' + m.name, 'kind': 'witness', 'roles': roles})
        (tops / 'objectives.json').write_text(json.dumps(specs, indent=1) + '\n')
        out = wd / 'sv2lean'
        rc, text = self._translate(job, out, ['--file', design.binds] + files +
                                   ['--objectives', str(tops / 'objectives.json')])
        if rc != 0:
            diag = _diagnostics(out)
            status = UNSUPPORTED if diag and diag[0]['kind'] != 'input' else ERROR
            detail = 'sv2lean cannot translate the models: {}'.format(
                _describe(diag) or (text or '').strip()[-500:])
            res.update({m.name: {'status': status, 'evidence': str(out / 'diagnostics.json'),
                                 'detail': detail} for m in todo})
            return res, None
        man = json.loads((out / 'manifest.json').read_text())
        rc, path = _run(job.sv2lean + ['lean-path'], wd, 60)
        lean_dir = Path(path.strip().splitlines()[-1]) if rc == 0 else None
        workspace = wd / 'lean'
        names = [(m.name, t) for m in todo for t in theorems(m.name)]
        problem = self._workspace(workspace, out, lean_dir, todo, design, man, job)
        if problem is None:
            rc, log = _run(lake + ['build', 'Propositions'], workspace, job.timeout * 4,
                           _env(lake))
            (wd / 'propositions.log').write_text(log or '')
            if rc != 0:
                problem = {'status': ERROR, 'evidence': str(wd / 'propositions.log'),
                           'detail': 'the generated propositions do not compile (a translator '
                                     'error): ' + ' | '.join(
                                         [l for l in (log or '').splitlines() if 'error' in l][:3])}
        if problem is not None:
            res.update({m.name: problem for m in todo})
            return res, None
        cov = _coverage(design, man, job)
        if job.action == PREPARE:
            _write_coverage(wd, cov)
            self._prepare(job, todo)
            res.update({m.name: {'status': MISSING,
                                 'evidence': str(workspace / 'Propositions.lean'),
                                 'detail': 'prepared: no proof checked (run prove)'}
                        for m in todo})
            return res, cov
        trusted = sorted(workspace.glob('Gen/*.lean')) + [workspace / 'Propositions.lean']
        # The semantics and the audit, with their compiled modules in their own packages.
        for root, mods in ((lean_dir, ['SVCore'] + ['SVCore.' + f.stem for f in sorted(
                lean_dir.glob('SVCore/*.lean'))]),
                           (lean_dir / '.lake' / 'packages' / 'asiclib', ['ASIClib.Audit'])):
            for mod in mods:
                rel = Path(*mod.split('.'))
                src = [d / rel.with_suffix('.lean') for d in (root, root / 'lean')]
                trusted += [f for f in src if f.is_file()]
                build = root / '.lake' / 'build' / 'lib' / 'lean'
                trusted.append(build / rel.with_suffix('.olean'))
        proof = proof_dir(job) / 'Proofs.lean'
        verdicts = proof_admission.admit(
            workspace, proof, [('Proofs.' + t, 'Propositions.' + t) for _, t in names], trusted,
            lake, job.timeout * 4, _env(lake))
        # What was admitted: the proof module and the propositions it was checked against.
        cov['admitted'] = {
            'proof_module': {'path': str(proof), 'sha256': proof_admission.sha256(proof)
                             if proof.is_file() else None},
            'propositions': {str(f.relative_to(workspace)): proof_admission.sha256(f)
                        for f in [workspace / 'Propositions.lean'] + sorted(
                            workspace.glob('Gen/*.lean'))}}
        _write_coverage(wd, cov)
        for m in todo:
            parts = [verdicts['Proofs.' + t] for t in theorems(m.name)]
            bad = [p for p in parts if p['status'] != PROVEN]
            if not bad:
                res[m.name] = {'status': PROVEN, 'evidence': parts[0]['evidence'],
                               'detail': '{} for every legal value of the parameters: {}'.format(
                                   m.proven, '; '.join(p['detail'] for p in parts)),
                               'axioms': sorted({a for p in parts for a in p['axioms'] or []})}
            else:
                res[m.name] = dict(bad[0], detail='; '.join(p['detail'] for p in bad))
        return res, cov

    def _workspace(self, workspace, out, lean_dir, models, design, man, job):
        """Write the Lake workspace of the propositions; a result for every model if it cannot."""
        if lean_dir is None or not (lean_dir / 'SVCore.lean').is_file():
            return {'status': ERROR, 'evidence': None,
                    'detail': "sv2lean's Lean library (SVCore) was not found"}
        asiclib = lean_dir / '.lake' / 'packages' / 'asiclib'
        if not asiclib.is_dir():
            return {'status': ERROR, 'evidence': None,
                    'detail': 'ASIClib is not fetched: run `lake build` in {}'.format(lean_dir)}
        shutil.rmtree(str(workspace), ignore_errors=True)
        (workspace / 'Gen').mkdir(parents=True)
        for f in sorted((out / 'Gen').glob('*.lean')):
            shutil.copy(str(f), str(workspace / 'Gen' / f.name))
        shutil.copy(str(lean_dir / 'lean-toolchain'), str(workspace / 'lean-toolchain'))
        (workspace / 'lakefile.toml').write_text('\n'.join([
            '# Generated by pulp-formal: the propositions of {} with free parameters.'.format(
                job.scope['dut']),
            'name = "pulp_formal_propositions"', 'defaultTargets = ["Propositions"]', '',
            '[[require]]', 'name = "sv2lean"', 'path = "{}"'.format(lean_dir), '',
            '[[require]]', 'name = "asiclib"', 'path = "{}"'.format(asiclib), '',
            '[[lean_lib]]', 'name = "Gen"', 'globs = ["Gen.+"]', 'roots = []', '',
            '[[lean_lib]]', 'name = "Propositions"', '',
            '[[lean_lib]]', 'name = "Proofs"', '']))
        objectives = {(o['top'], o['kind']): o for o in man['objectives']}
        lines = ['/-',
                 'Generated by pulp-formal: the propositions of the obligations of `{}` with free '
                 'parameters. Do not edit.'.format(job.scope['dut']), '',
                 'Each proposition is the objective that sv2lean lowered from a model of',
                 '`models.py`; a proof module proves `Proofs.<name> : Propositions.<name>`.', '-/']
        lines += ['import Gen.pf_{}'.format(m.name) for m in models]
        lines += ['', 'namespace Propositions', '']
        for m in models:
            obj = objectives[('pf_' + m.name, _kind(m))]
            lines += ['/-- `{}`: {}. -/'.format(m.name, m.proven),
                      'def {} : Prop := {}'.format(m.name, obj['lean']['objective']), '']
            if m.name in WITNESSES:
                obj = objectives[('pf_' + m.name, 'witness')]
                lines += ['/-- Some legal value of the parameters has an input in the domain of '
                          'the spec: the legal parameters are not empty. -/',
                          'def {} : Prop := {}'.format(WITNESSES[m.name],
                                                       obj['lean']['objective']), '']
        lines += ['end Propositions', '']
        (workspace / 'Propositions.lean').write_text('\n'.join(lines))
        return None

    def _prepare(self, job, models):
        """The scaffold of the proof module: each theorem to prove, by `sorry`."""
        scaffold = ['import Propositions', '', '/-! Scaffold generated by `pulp-formal prepare`: '
                    'replace each `sorry` with a proof. -/', '', 'namespace Proofs', '']
        for m in models:
            for t in theorems(m.name):
                scaffold += ['theorem {} : Propositions.{} := by'.format(t, t), '  sorry', '']
        scaffold += ['end Proofs', '']
        (job.workdir / 'Proofs.scaffold.lean').write_text('\n'.join(scaffold))


def _env(lake):
    """The environment of Lake command `lake`: its directory on the PATH, if it has one."""
    env = dict(os.environ)
    if os.sep in lake[0]:
        env['PATH'] = str(Path(lake[0]).parent) + os.pathsep + env.get('PATH', '')
    return env


def _diagnostics(out):
    path = Path(out) / 'diagnostics.json'
    try:
        return json.loads(path.read_text())
    except (OSError, ValueError):
        return []


def _describe(diag):
    return '; '.join('{}: {}: {}'.format(d.get('location'), d.get('kind'), d.get('message'))
                     for d in diag)


def _write_coverage(wd, cov):
    (wd / 'coverage.json').write_text(json.dumps(cov, indent=1, sort_keys=True) + '\n')


def _coverage(design, man, job):
    """What the claim covers: the free parameters with their declared types, and the legality
    (the canonical spec's parameter-only assumptions)."""
    dut = design.decls[job.scope['dut']]
    domain = [o for o in man['objectives'] if o['top'] == 'pf_domain' and o['kind'] == 'cover']
    legality = []
    if domain:
        legality = [{'id': a['label'], 'predicate': a['text'], 'source': a['location'],
                     'instance': a['path']} for a in domain[0]['static_assumptions']]
    return {
        'kind': 'free_parameters',
        'parameters': {p.name: {'binding': FREE, 'sv_type': p.type or 'type'}
                       for p in dut.params if p.public},
        'legality': {'source': 'canonical_sv_spec', 'assumptions': legality},
        'temporal': job.scope['fragment'],
        'semantics': man['semantics'],
        'sources': man['inputs']['files'],
        'propositions': {'{}.{}'.format(o['top'], o['kind']): o['lean']
                         for o in man['objectives']},
    }
