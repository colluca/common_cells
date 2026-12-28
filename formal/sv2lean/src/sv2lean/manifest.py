# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Build the manifest of a translation, which records its inputs and outputs.

[`manifest`][sv2lean.manifest.manifest] builds the manifest, which `sv2lean translate` writes
to `manifest.json` in the output directory.
"""

import hashlib
from pathlib import Path

from . import __version__

# sv2lean's Lean library, whose SVCore gives the generated programs their meaning.
LEAN_DIR = Path(__file__).resolve().parents[2] / 'lean'
# The files of the Lean library that define the semantics, relative to LEAN_DIR.
_SEMANTICS = ['SVCore.lean']


def _sha256(text_or_bytes):
    """Return the SHA-256 hash of a string (encoded as UTF-8) or of bytes, as hex."""
    data = text_or_bytes.encode() if isinstance(text_or_bytes, str) else text_or_bytes
    return hashlib.sha256(data).hexdigest()


def _semantics():
    """Return the hashes of the Lean files that define the semantics, and the Lean toolchain."""
    out = {'files': {}, 'toolchain': None}
    for rel in _SEMANTICS:
        path = LEAN_DIR / rel
        out['files'][rel] = _sha256(path.read_bytes()) if path.is_file() else None
    tc = LEAN_DIR / 'lean-toolchain'
    out['toolchain'] = tc.read_text().strip() if tc.is_file() else None
    return out


def _desc(ref):
    """Return a width, given as `('num', n)` or `('fn', f)`, as a number or a Lean term."""
    return ref[1] if ref[0] == 'num' else ref[1]('p')


def manifest(modules, packages, objectives, sources, files):
    """Build the manifest of a translation and return it as a dictionary, ready for JSON.

    `modules` are the translated modules, as the lowering ([`lower`][sv2lean.lower]) produces
    them, `packages` are the translated packages, and `objectives` are the manifest entries of the objectives, as
    [`objectives.lower`][sv2lean.objectives.lower] returns them. `sources` are the
    [`Sources`][sv2lean.slang_source.Sources] that were read, and `files` maps the path of each
    output file to its contents. The manifest records:

    - what was read: the input files, including those included by others, with their SHA-256
      hashes, and the command line, including the defines;
    - with which semantics: the hashes of the Lean files that define it (`SVCore.lean`) and the
      Lean toolchain;
    - what was produced: each translated module with its parameters, ports, choices,
      registers, properties and obligations, the items of each package that they use, the
      objectives, and the SHA-256 hash of every
      output file.
    """
    base = sources.base
    inputs = []
    for path in sources.files():
        p = Path(path)
        try:
            shown = str(p.relative_to(base)) if base else path
        except ValueError:
            shown = path
        inputs.append({'path': shown, 'sha256': _sha256(p.read_bytes())})
    mods = []
    for m in modules:
        mods.append({
            'name': m.name, 'location': m.loc, 'lean_module': m.lean_module,
            'namespace': m.ns, 'sequential': m.sequential,
            'parameters': [{'name': n, 'lean_field': f, 'sv_type': t, 'lean_type': lt}
                           for n, f, t, lt in m.params],
            'inputs': [{'name': n, 'lean': f, 'width': str(_desc(r))} for n, f, r in m.inputs],
            'outputs': [{'name': n, 'lean': f, 'width': str(_desc(r))}
                        for n, f, r in m.outputs],
            'choices': [{'lean': f, 'width': str(_desc(r)), 'what': d}
                        for f, r, d in m.choices],
            'registers': [{'name': n, 'lean': f, 'width': str(_desc(r))}
                          for n, f, r in m.registers],
            'clock': m.clock,
            'properties': [{'path': '.'.join(p.path), 'label': p.label, 'flavor': p.flavor,
                            'static': p.static, 'accessor': '{}.{}'.format(m.ns, p.accessor),
                            'location': p.loc, 'text': p.text, 'labeled': p.labeled}
                           for p in m.props],
            'untranslated_properties': [{'label': c.label, 'flavor': c.flavor,
                                         'location': str(c.loc), 'text': c.text}
                                        for c in m.untranslated],
            'obligations': [{'prop': p, 'location': l, 'why': w} for p, l, w in m.wf],
            'instantiates': m.deps, 'packages': m.packages,
        })
    return {
        'tool': 'sv2lean', 'version': __version__,
        'semantics': _semantics(),
        'inputs': {'command': sources.args, 'files': inputs},
        'modules': mods,
        'packages': [{'name': p.name, 'lean_module': p.ns,
                      'items': [{'lean': '{}.{}'.format(p.ns, name), 'location': loc}
                                for name, loc in sorted(p.sourcemap.items())]}
                     for p in packages],
        'objectives': objectives,
        'outputs': {rel: _sha256(text) for rel, text in sorted(files.items())},
    }
