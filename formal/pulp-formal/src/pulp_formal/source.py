# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""The declarations of modules, as written in their sources: their parameter port lists,
their ports with their declared types, the modules they instantiate and their properties.

The verification harnesses (`harnesses.py`) declare their parameters and ports with this text, so
that one harness can be bound either way: to the values of a configuration, or left free. It
is read from slang's source-level syntax (pyslang), with slang's own driver, so a command file
means what it means to slang; nothing is elaborated."""

import dataclasses
import shlex
from pathlib import Path

from pyslang import driver, parsing, syntax

from .util import DEFINES


class SourceError(Exception):
    """The sources cannot be read, or declare something a harness cannot repeat."""


@dataclasses.dataclass(frozen=True)
class Property:
    """An assertion, assumption or cover statement."""
    flavor: str       # assert, assume, cover, or the AST's kind for any other
    concurrent: bool  # a concurrent property, with a clock; otherwise immediate
    procedure: str    # the kind of procedure it is in: Initial, Final, AlwaysComb, ...


@dataclasses.dataclass(frozen=True)
class Param:
    """A parameter or localparam of a parameter port list."""
    name: str
    kind: str      # parameter, localparam, type (a type parameter) or localtype
    type: str      # the declared type, '' if implicit ('type' parameters: '')
    default: str   # its value (or type), '' if none
    dims: str      # unpacked dimensions after the name, '' if none

    def declaration(self, value=None):
        """Its declaration in a parameter port list; `value` replaces the default."""
        kw = 'localparam' if self.kind in ('localparam', 'localtype') else 'parameter'
        value = self.default if value is None else str(value)
        if self.kind in ('type', 'localtype'):
            return '{} type {}{}'.format(kw, self.name, ' = ' + value if value else '')
        words = [kw] + ([self.type] if self.type else []) + [self.name + self.dims]
        return ' '.join(words) + (' = ' + value if value else '')

    @property
    def public(self):
        return self.kind in ('parameter', 'type')


@dataclasses.dataclass(frozen=True)
class Port:
    name: str
    direction: str  # input, output, inout or ref
    type: str       # the declared data type


@dataclasses.dataclass
class Module:
    name: str
    params: list      # Param, in order
    ports: list       # Port, in order
    instances: list   # names of the modules instantiated, also in generate blocks
    properties: list  # Property of each property statement in its syntax
    error: str = ''   # why a harness cannot declare it again; only a harness that needs it fails

    def port_types(self):
        return {p.name: p.type for p in self.ports}

    def public_params(self):
        return [p.name for p in self.params if p.public]


def text(node):
    """The source text of a node, on one line, without comments."""
    out = []

    def tokens(n):
        if n is None:
            return
        if isinstance(n, parsing.Token):
            yield n
            return
        for i in range(len(n)):
            yield from tokens(n[i])
    for tok in tokens(node):
        if tok.isMissing:
            continue
        if out and any(str(t.kind).split('.')[-1] in ('Whitespace', 'EndOfLine', 'LineComment',
                                                     'BlockComment') for t in tok.trivia):
            out.append(' ')
        out.append(tok.rawText)
    return ''.join(out).strip()


def _present(tok):
    return tok is not None and not tok.isMissing and str(tok.kind) != 'TokenKind.Unknown'


def _items(seplist):
    return [n for n in (seplist or []) if not isinstance(n, parsing.Token)]


_FLAVORS = {'ImmediateAssertStatement': ('assert', False),
            'ImmediateAssumeStatement': ('assume', False),
            'ImmediateCoverStatement': ('cover', False),
            'AssertPropertyStatement': ('assert', True),
            'AssumePropertyStatement': ('assume', True),
            'CoverPropertyStatement': ('cover', True),
            'CoverSequenceStatement': ('cover', True),
            'RestrictPropertyStatement': ('RestrictProperty', True),
            'ExpectPropertyStatement': ('ExpectProperty', True)}
_PROCEDURES = {'AlwaysCombBlock': 'AlwaysComb', 'AlwaysFFBlock': 'AlwaysFF',
               'AlwaysLatchBlock': 'AlwaysLatch', 'AlwaysBlock': 'Always',
               'InitialBlock': 'Initial', 'FinalBlock': 'Final'}


def read(flist):
    """{module name: Module} of every module declared in the sources of the slang command
    file `flist`, and the sorted names of their packages."""
    sk = syntax.SyntaxKind
    args = ['slang', '-F', str(Path(flist).resolve())] + ['-D' + d for d in DEFINES]
    d = driver.Driver()
    d.addStandardArgs()
    if not (d.parseCommandLine(shlex.join(args)) and d.processOptions() and
            d.parseAllSources()):
        raise SourceError('slang could not read {}'.format(' '.join(args[1:])))
    modules, packages = {}, set()
    trees = list(d.syntaxTrees)
    for tree in trees:
        errors = [x for x in tree.diagnostics if x.isError()]
        if errors:
            raise SourceError('syntax error in {}'.format(
                d.sourceManager.getFullPath(errors[0].location.buffer)))
        for m in tree.root.members:
            if m.kind == sk.PackageDeclaration:
                packages.add(m.header.name.valueText)
            elif m.kind == sk.ModuleDeclaration:
                name = m.header.name.valueText
                if name in modules:
                    raise SourceError('module {} is declared twice'.format(name))
                try:
                    modules[name] = _module(m, sk)
                except SourceError as e:
                    modules[name] = Module(name, [], [], [], [], str(e))
    # The trees own the syntax nodes: they are read before this returns.
    del trees
    return modules, sorted(packages)


def _module(m, sk):
    hdr = m.header
    params = []
    if hdr.parameters is not None:
        local = False
        for decl in _items(hdr.parameters.declarations):
            if _present(decl.keyword):
                local = decl.keyword.valueText == 'localparam'
            for dec in _items(decl.declarators):
                dims = ''.join(text(x) for x in _items(getattr(dec, 'dimensions', None)))
                if decl.kind == sk.TypeParameterDeclaration:
                    default = text(dec.assignment.type) if dec.assignment is not None else ''
                    params.append(Param(dec.name.valueText, 'localtype' if local else 'type', '',
                                        default, dims))
                else:
                    default = text(dec.initializer.expr) if dec.initializer is not None else ''
                    params.append(Param(dec.name.valueText, 'localparam' if local else
                                        'parameter', text(decl.type), default, dims))
    ports = []
    if hdr.ports is not None:
        if hdr.ports.kind != sk.AnsiPortList:
            raise SourceError('{}: only ANSI port lists can be declared again in a harness'.format(
                hdr.name.valueText))
        for p in _items(hdr.ports.ports):
            if p.kind != sk.ImplicitAnsiPort or p.header.kind not in (sk.VariablePortHeader,
                                                                       sk.NetPortHeader):
                raise SourceError('{}: port {} cannot be declared again in a harness'.format(
                    hdr.name.valueText, text(p)))
            h = p.header
            if p.declarator.dimensions and len(_items(p.declarator.dimensions)):
                raise SourceError('{}: port {} has unpacked dimensions'.format(
                    hdr.name.valueText, p.declarator.name.valueText))
            if not _present(h.direction):
                raise SourceError('{}: port {} has no direction of its own'.format(
                    hdr.name.valueText, p.declarator.name.valueText))
            typ = text(h.dataType)
            if not typ or typ.startswith('[') or typ.split()[0] in ('signed', 'unsigned'):
                typ = ('logic ' + typ).strip()
            ports.append(Port(p.declarator.name.valueText, h.direction.valueText, typ))
    instances, properties = [], []

    def visit(n, procedure):
        if n is None or isinstance(n, parsing.Token):
            return
        kind = str(n.kind).split('.')[-1]
        if kind == 'HierarchyInstantiation':
            instances.append(n.type.valueText)
        procedure = _PROCEDURES.get(kind, procedure)
        if kind in _FLAVORS:
            flavor, concurrent = _FLAVORS[kind]
            properties.append(Property(flavor, concurrent, procedure))
        for i in range(len(n)):
            visit(n[i], procedure)
    for member in m.members:
        visit(member, '')
    return Module(hdr.name.valueText, params, ports, sorted(set(instances)), properties)
