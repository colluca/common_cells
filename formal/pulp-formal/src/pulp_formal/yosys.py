# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""What the runner knows about Yosys: how sources are read, cell types, netlist and RTLIL
dumps, log messages."""

import json
import re
from pathlib import Path

# Cells that hold state. Their presence makes a single-step proof incomplete.
STATE_CELLS = {
    '$dff', '$dffe', '$adff', '$adffe', '$sdff', '$sdffe', '$sdffce', '$dffsr', '$dffsre',
    '$aldff', '$aldffe', '$dlatch', '$adlatch', '$dlatchsr', '$sr', '$ff', '$mem', '$mem_v2',
    '$memrd', '$memrd_v2', '$memwr', '$memwr_v2', '$meminit', '$meminit_v2', '$anyinit'}
STATE_CELL_RE = re.compile(r'^\$_(.*DFF.*|.*DLATCH.*|SR_.*|FF_)$')

# Formal cells, which must not appear in a DUT or spec of the supported fragment.
FORMAL_CELLS = {
    '$assert', '$assume', '$cover', '$live', '$fair', '$check', '$anyconst', '$anyseq',
    '$allconst', '$allseq', '$anyinit', '$initstate', '$print'}

# Cells that would restrict the inputs or the proof in the final miter. `$anyseq` is
# allowed there: the runner inserts it for undefined DUT bits, which only makes the DUT
# side less constrained.
CONSTRAINT_CELLS = {'$assume', '$fair', '$live', '$anyconst', '$allconst', '$allseq'}

_RTLIL_CELL_RE = re.compile(r'^\s*cell\s+(\S+)\s', re.M)

# Verdicts printed by `sat -prove`.
SAT_SUCCESS = 'SAT proof finished - no model found: SUCCESS!'
SAT_FAIL = 'SAT proof finished - model found: FAIL!'


def read_slang(flist, cfg, top):
    """`read_slang` command elaborating `top`, with the parameter values `cfg`, from the
    slang command file `flist`."""
    return 'read_slang --std 1800-2017 -F {} {} --top {}'.format(
        flist, ' '.join('-G {}={}'.format(k, v) for k, v in cfg.items()), top)


def state_cells(cells):
    return sorted({c for c in cells if c in STATE_CELLS or STATE_CELL_RE.match(c)})


def formal_cells(cells):
    return sorted({c for c in cells if c in FORMAL_CELLS})


def constraint_cells(cells):
    return sorted({c for c in cells if c in CONSTRAINT_CELLS})


def rtlil_cells(text):
    """Types of all cells in an RTLIL dump, one entry per cell."""
    return _RTLIL_CELL_RE.findall(text)


def read_netlist(json_path, module):
    """Ports ({name: (direction, width)}) and cell types of a module in a `write_json` dump."""
    data = json.loads(Path(json_path).read_text())
    mod = data['modules'].get(module)
    if mod is None:
        raise KeyError('module {} not found in {}'.format(module, json_path))
    ports = {n: (p['direction'], len(p['bits'])) for n, p in mod['ports'].items()}
    return ports, [c['type'] for c in mod['cells'].values()]
