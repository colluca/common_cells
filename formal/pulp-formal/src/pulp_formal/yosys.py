# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""What the runner knows about Yosys and its slang frontend: how sources are read, the AST,
cell types, netlist dumps, log messages."""

import dataclasses
import json
import re
from pathlib import Path

# Cells that hold state. Their presence makes a single-step proof incomplete.
STATE_CELLS = {
    '$dff', '$dffe', '$adff', '$adffe', '$sdff', '$sdffe', '$sdffce', '$dffsr', '$dffsre',
    '$aldff', '$aldffe', '$dlatch', '$adlatch', '$dlatchsr', '$sr', '$ff', '$mem', '$mem_v2',
    '$memrd', '$memrd_v2', '$memwr', '$memwr_v2', '$meminit', '$meminit_v2', '$anyinit'}
STATE_CELL_RE = re.compile(r'^\$_(.*DFF.*|.*DLATCH.*|SR_.*|FF_)$')

# Formal cells. The frontend reads every assertion, assumption and cover statement as a
# $check cell of that flavor, and a message printed by a design as a $print cell. Formal
# cells of other types do not come from standard SystemVerilog.
FORMAL_CELLS = {
    '$assert', '$assume', '$cover', '$live', '$fair', '$check', '$anyconst', '$anyseq',
    '$allconst', '$allseq', '$anyinit', '$initstate', '$print'}
PROPERTY = '$check'
# The flavors of $check cell that a spec may state, as the runner gives them a meaning.
PROPERTY_FLAVORS = ('assert', 'assume')
# Commands that turn every $check cell into an $assert or $assume cell. An initial property,
# e.g. a parameter check in an `initial` block, is triggered at initialization, and
# `chformal -lower` refuses a triggered property until `async2sync` has made its trigger
# part of the first step. The frontend refuses an initial property that reads a signal, so
# its condition is a constant. In a design without state, `async2sync` changes nothing else.
LOWER_PROPERTIES = ['async2sync', 'chformal -lower']

# Verdicts printed by `sat -prove`, and by `sat` when it looks for any model.
SAT_SUCCESS = 'SAT proof finished - no model found: SUCCESS!'
SAT_FAIL = 'SAT proof finished - model found: FAIL!'
SAT_MODEL = 'SAT solving finished - model found:'
SAT_NO_MODEL = 'SAT solving finished - no model found.'


def read_slang(flist, cfg, top, files=()):
    """`read_slang` command elaborating `top`, with the parameter values `cfg`, from the
    slang command file `flist` and the extra source `files`. The hierarchy is kept: every
    instance becomes a module of its own, so that the properties a module states itself can
    be told from those of the instances in it."""
    return 'read_slang --std 1800-2017 --keep-hierarchy -F {} {} {} --top {}'.format(
        flist, _overrides(cfg), ' '.join(str(f) for f in files), top)


def read_ast(flist, cfg, tops):
    """`read_slang` command that elaborates `tops`, with the parameter values `cfg`, and
    prints their AST on stdout instead of building a netlist."""
    return 'read_slang --std 1800-2017 -F {} {} {} --ast-compilation-only --dump-ast'.format(
        flist, _overrides(cfg), ' '.join('--top ' + t for t in tops))


def _overrides(cfg):
    return ' '.join('-G {}={}'.format(k, v) for k, v in cfg.items())


# The AST --------------------------------------------------------------------------------

@dataclasses.dataclass
class Instance:
    """An instance in slang's AST."""
    definition: str   # the module it instantiates
    ports: dict       # {name: direction}, with direction In, Out, InOut or Ref
    params: list      # names of the parameters that an instantiation can override
    instances: list   # the instances inside it, also those in generate blocks and arrays

    def descendants(self):
        for inst in self.instances:
            yield inst
            yield from inst.descendants()


def parse_ast(output):
    """The top-level instances of the AST that `read_ast` printed in `output`."""
    match = re.search(r'^\{', output, re.M)
    if match is None:
        raise ValueError('no AST in the output')
    root, _ = json.JSONDecoder().raw_decode(output[match.start():])
    return [_instance(n) for n in _find_instances(root)]


def _find_instances(node):
    """The instances in `node` that are not inside another instance."""
    if isinstance(node, dict):
        if node.get('kind') == 'Instance':
            return [node]
        node = list(node.values())
    if isinstance(node, list):
        return [inst for n in node for inst in _find_instances(n)]
    return []


def _instance(node):
    body = node['body']
    members = body.get('members', [])
    return Instance(
        # Given as '<address> <name>'.
        definition=body['definition'].split()[-1],
        ports={m['name']: m.get('direction') for m in members if m.get('kind') == 'Port'},
        params=[m['name'] for m in members
                if m.get('kind') in ('Parameter', 'TypeParameter') and not m.get('isLocal')],
        instances=[_instance(n) for n in _find_instances(members)])


# Cells ----------------------------------------------------------------------------------

def state_cells(cells):
    return sorted({c for c in cells if c in STATE_CELLS or STATE_CELL_RE.match(c)})


def formal_cells(cells):
    return sorted({c for c in cells if c in FORMAL_CELLS})


@dataclasses.dataclass(frozen=True)
class Property:
    """A $check cell: an assertion, assumption or cover statement."""
    flavor: str    # assert, assume or cover
    clocked: bool  # sampled on a clock, not checked in every state
    own: bool      # stated by the top module itself, not by an instance inside it


@dataclasses.dataclass
class Netlist:
    """A design in a `write_json` dump, with its hierarchy kept. Cells and properties are
    listed once per instance, as they are once flattened."""
    ports: dict       # {name: (direction, width)} of the top module
    cells: list       # types of all cells that are not instances of modules
    properties: list  # Property of every $check cell


def read_netlist(json_path, top):
    """The design under the module `top` in a `write_json` dump."""
    modules = json.loads(Path(json_path).read_text())['modules']
    if top not in modules:
        raise KeyError('module {} not found in {}'.format(top, json_path))
    ports = {n: (p['direction'], len(p['bits'])) for n, p in modules[top]['ports'].items()}
    netlist = Netlist(ports, [], [])

    def walk(name, own):
        for cell in modules[name]['cells'].values():
            if cell['type'] in modules:
                walk(cell['type'], False)
                continue
            netlist.cells.append(cell['type'])
            if cell['type'] == PROPERTY:
                params = cell['parameters']
                # Triggered with no trigger signal: an initial property, not a clocked one.
                clocked = (_int(params.get('TRG_ENABLE', 0)) != 0 and
                           _int(params.get('TRG_WIDTH', 0)) > 0)
                netlist.properties.append(Property(params.get('FLAVOR'), clocked, own))

    walk(top, True)
    return netlist


def _int(value):
    """A parameter value in a `write_json` dump: an integer, or a string of bits."""
    return int(value, 2) if isinstance(value, str) else int(value)
