# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Write the output of a translation to a directory.

[`write`][sv2lean.emit.write] writes a Lean module for each translated module, which also
states the objectives on that module, together with a JSON dump of the AST of each module, the
source map and the manifest.
"""

import json
from pathlib import Path

from . import objectives, parametric_ir
from .manifest import manifest


def write(out, translator, specs, sources):
    """Write the output of a translation to the directory `out` and return its manifest.

    `translator` is the [`Translator`][sv2lean.lower.Translator] that translated the modules,
    `specs` are the objectives as [`read`][sv2lean.objectives.read] returns them, and
    `sources` are the [`Sources`][sv2lean.slang_source.Sources] that were read. The function
    writes these files:

    - `Gen/<module>.lean`, the Lean module of each translated module, which also states the
      objectives whose top is that module;
    - `ir/<module>.json`, a JSON dump of the AST of each module (see
      [`parametric_ir`][sv2lean.parametric_ir]);
    - `sourcemap.json`, which gives the source location of each generated Lean definition;
    - `manifest.json`, the manifest of the translation (see [`manifest`][sv2lean.manifest]).

    The output is deterministic: identical inputs give identical bytes.
    """
    out = Path(out)
    modules = translator.order()
    files = {}
    tops = _by_top(specs)
    objective_entries = []
    for m in modules:
        text = m.text
        if m.name in tops:
            end = 'end {}\n'.format(m.ns)
            assert text.endswith(end)
            text = text[:-len(end)]
            for spec in tops[m.name]:
                obj, entry = objectives.lower(m, spec, translator.done)
                text += obj + '\n'
                objective_entries.append(entry)
            text += end
        files['Gen/{}.lean'.format(m.name)] = text
        files['ir/{}.json'.format(m.name)] = json.dumps(
            parametric_ir.dump(m.ir), indent=1, sort_keys=True) + '\n'
    files['sourcemap.json'] = json.dumps(
        {m.lean_module: m.sourcemap for m in modules}, indent=1, sort_keys=True) + '\n'
    man = manifest(modules, objective_entries, sources, files)
    files['manifest.json'] = json.dumps(man, indent=1, sort_keys=True) + '\n'
    out.mkdir(parents=True, exist_ok=True)
    for rel, text in files.items():
        path = out / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    return man


def _by_top(specs):
    """Group the objectives `specs` by their top module.

    Return a dictionary that maps the name of each top module to its objectives, in the order
    of `specs`.
    """
    tops = {}
    for s in specs:
        tops.setdefault(s['top'], []).append(s)
    return tops
