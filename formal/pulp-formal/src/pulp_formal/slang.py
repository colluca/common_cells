# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""What the runner knows about the slang frontend, which Yosys loads as a plugin: how sources
are listed and read, its AST, and the netlists it builds."""

import dataclasses
import json
import re
from pathlib import Path

from .util import HDL_SUFFIXES

PLUGIN = 'plugin -i slang.so'

# Cells that hold state.
STATE_CELLS = {
    '$dff', '$dffe', '$adff', '$adffe', '$sdff', '$sdffe', '$sdffce', '$dffsr', '$dffsre',
    '$aldff', '$aldffe', '$dlatch', '$adlatch', '$dlatchsr', '$sr', '$ff', '$mem', '$mem_v2',
    '$memrd', '$memrd_v2', '$memwr', '$memwr_v2', '$meminit', '$meminit_v2', '$anyinit'}
STATE_CELL_RE = re.compile(r'^\$_(.*DFF.*|.*DLATCH.*|SR_.*|FF_)$')


def read_slang(flist, cfg, top, files=(), options=''):
    """`read_slang` command elaborating `top`, with the parameter values `cfg`, from the
    slang command file `flist` and the extra source `files`. The hierarchy is kept: every
    instance becomes a module of its own, so that the properties inside an instance can be
    told from those of the others."""
    return 'read_slang --std 1800-2017 --keep-hierarchy {} -F {} {} {} --top {}'.format(
        options, flist, _overrides(cfg), ' '.join(str(f) for f in files), top)


def read_ast(flist, cfg, tops, files=()):
    """`read_slang` command that elaborates `tops`, with the parameter values `cfg`, from the
    slang command file `flist` and the extra source `files`, and prints their AST on stdout
    instead of building a netlist."""
    return 'read_slang --std 1800-2017 -F {} {} {} {} --ast-compilation-only --dump-ast'.format(
        flist, _overrides(cfg), ' '.join(str(f) for f in files),
        ' '.join('--top ' + t for t in tops))


def _overrides(cfg):
    return ' '.join('-G {}={}'.format(k, v) for k, v in cfg.items())


class FileListError(Exception):
    """The sources cannot be listed from the slang command file."""


# Sources --------------------------------------------------------------------------------

def sources(flist):
    """The HDL sources that the slang command file `flist` lists, also through the command
    files it includes with -F."""
    return [Path(value) for kind, value in flist_entries(flist) if kind == 'file']


def flist_entries(flist):
    """The entries of the slang command file `flist`, in order, also those of the command
    files it includes with -F: (kind, value) with kind `incdir` or `file`, and an absolute
    path as value, or `define`, with a `NAME` or `NAME=VALUE` value. Any other option is an
    error, as its sources could be missed. Files that do not exist are left out."""
    flist = Path(flist)
    try:
        text = flist.read_text()
    except OSError as e:
        raise FileListError('cannot read the file list: {}'.format(e))
    text = re.sub(r'//[^\n]*', ' ', re.sub(r'/\*.*?\*/', ' ', text, flags=re.S))
    tokens = iter(text.split())
    found = []
    for token in tokens:
        if token.startswith('+incdir+'):
            found += [('incdir', str((flist.parent / d).resolve()))
                      for d in token[len('+incdir+'):].split('+') if d]
        elif token.startswith('+define+'):
            found += [('define', d) for d in token[len('+define+'):].split('+') if d]
        elif token.startswith('+'):
            continue
        elif token == '-F':
            # Paths in a command file given with -F are relative to it.
            found += flist_entries(flist.parent / next(tokens, ''))
        elif token.startswith('-'):
            raise FileListError('{}: cannot list the sources with option {}'.format(flist, token))
        elif token.endswith(HDL_SUFFIXES):
            path = flist.parent / token
            if path.is_file():
                found.append(('file', str(path.resolve())))
    return found


# The AST --------------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class AstProperty:
    """An assertion, assumption or cover statement in slang's AST."""
    flavor: str       # assert, assume, cover, or the AST's kind for any other
    concurrent: bool  # a concurrent property, with a clock; otherwise immediate
    procedure: str    # the kind of procedure it is in: Initial, Final, AlwaysComb, ...


@dataclasses.dataclass
class Instance:
    """An instance in slang's AST."""
    definition: str   # the module it instantiates
    ports: dict       # {name: direction}, with direction In, Out, InOut or Ref
    params: list      # names of the parameters that an instantiation can override
    instances: list   # the instances inside it, also those in generate blocks and arrays
    properties: list = dataclasses.field(default_factory=list)  # AstProperty it states itself
    type_params: list = dataclasses.field(default_factory=list)  # those of `params` that are types
    port_types: dict = dataclasses.field(default_factory=dict)  # {port: its type, as in the AST}

    def descendants(self):
        for inst in self.instances:
            yield inst
            yield from inst.descendants()


@dataclasses.dataclass
class Ast:
    instances: list  # Instance of each top module
    packages: list   # names of the packages of the sources


def parse_ast(output):
    """The AST that `read_ast` printed in `output`."""
    match = re.search(r'^\{', output, re.M)
    if match is None:
        raise ValueError('no AST in the output')
    root, _ = json.JSONDecoder().raw_decode(output[match.start():])
    members = root.get('members', [])
    return Ast([_instance(n) for n in _find_instances(root)],
               sorted({p['name'] for unit in members if unit.get('kind') == 'CompilationUnit'
                       for p in unit.get('members', []) if p.get('kind') == 'Package'}))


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
        instances=[_instance(n) for n in _find_instances(members)],
        properties=list(_find_properties(members)),
        type_params=[m['name'] for m in members
                     if m.get('kind') == 'TypeParameter' and not m.get('isLocal')],
        # A type declared with a parameter is given as '<address> <module>.<parameter>'.
        port_types={m['name']: m.get('type') for m in members if m.get('kind') == 'Port'})


# The flavor of each kind of assertion in slang's AST.
_FLAVORS = {'Assert': 'assert', 'Assume': 'assume', 'CoverProperty': 'cover',
            'CoverSequence': 'cover'}


def _find_properties(node, procedure=''):
    """The properties in `node` that are not inside an instance in it. Generate blocks that
    are not instantiated are not in the AST."""
    if isinstance(node, list):
        for n in node:
            yield from _find_properties(n, procedure)
        return
    if not isinstance(node, dict) or node.get('kind') == 'Instance':
        return
    kind = node.get('kind')
    if kind == 'ProceduralBlock':
        procedure = node.get('procedureKind', '')
    if kind in ('ImmediateAssertion', 'ConcurrentAssertion'):
        yield AstProperty(_FLAVORS.get(node.get('assertionKind'), node.get('assertionKind')),
                          kind == 'ConcurrentAssertion', procedure)
        return
    for value in node.values():
        yield from _find_properties(value, procedure)


# Netlists -------------------------------------------------------------------------------

@dataclasses.dataclass
class Netlist:
    """A design in a `write_json` dump, with its hierarchy kept."""
    ports: dict  # {name: (direction, width)} of the top module
    state: list  # types of the cells that hold state, once per instance


def read_netlist(json_path, top):
    """The design under the module `top` in a `write_json` dump."""
    modules = json.loads(Path(json_path).read_text())['modules']
    if top not in modules:
        raise KeyError('module {} not found in {}'.format(top, json_path))
    ports = {n: (p['direction'], len(p['bits'])) for n, p in modules[top]['ports'].items()}
    netlist = Netlist(ports, [])

    def walk(name):
        for cell in modules[name]['cells'].values():
            if cell['type'] in modules:
                walk(cell['type'])
            elif cell['type'] in STATE_CELLS or STATE_CELL_RE.match(cell['type']):
                netlist.state.append(cell['type'])

    walk(top)
    return netlist
