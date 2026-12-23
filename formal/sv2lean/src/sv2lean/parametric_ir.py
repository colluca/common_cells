# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Define the node classes of the AST that sv2lean builds for each module.

The AST sits between slang's syntax tree and the Lean output: the
[`Reader`][sv2lean.slang_source.Reader] builds it from the syntax tree, and the
[`Translator`][sv2lean.lower.Translator] translates it to Lean. The AST describes the module as
written, for all values of its parameters: a parameter stays a name, a range such as
`[Width-1:0]` stays two expressions over the parameter, and a loop stays a
loop. Every node records its source location, a [`Loc`][sv2lean.diagnostics.Loc], in its `loc`
field.

The root of the AST is a [`ParametricModule`][sv2lean.parametric_ir.ParametricModule]. Its
other nodes are module items ([`ContAssign`][sv2lean.parametric_ir.ContAssign],
[`AlwaysComb`][sv2lean.parametric_ir.AlwaysComb], [`AlwaysFF`][sv2lean.parametric_ir.AlwaysFF],
[`Instance`][sv2lean.parametric_ir.Instance], ...), statements
([`Assign`][sv2lean.parametric_ir.Assign], [`If`][sv2lean.parametric_ir.If],
[`ForDown`][sv2lean.parametric_ir.ForDown], ...), expressions
([`Ident`][sv2lean.parametric_ir.Ident], [`Binary`][sv2lean.parametric_ir.Binary],
[`BitSel`][sv2lean.parametric_ir.BitSel], ...) and data types
([`TypeSpec`][sv2lean.parametric_ir.TypeSpec]). [`dump`][sv2lean.parametric_ir.dump] converts
an AST to JSON, for inspection.
"""

import dataclasses
from typing import List, Optional, Tuple

from .diagnostics import Loc


# Expressions ----------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class Ident:
    """A reference to a name, such as a signal, a parameter or a loop variable.

    `name` is the name that is referenced.
    """
    loc: Loc
    name: str


@dataclasses.dataclass(frozen=True)
class IntLit:
    """An integer literal, such as `8'hff` or `3`.

    `value` is its value and `signed` tells whether it is signed. `width` is its width in
    bits, or None if the literal is unsized, in which case it has 32 bits. `text` is the
    literal as written.
    """
    loc: Loc
    value: int
    width: Optional[int]
    signed: bool
    text: str


@dataclasses.dataclass(frozen=True)
class Fill:
    """The unbased unsized literal `'0` or `'1`, which sets every bit of the width its context
    gives it.

    `bit` is 0 or 1.
    """
    loc: Loc
    bit: int


@dataclasses.dataclass(frozen=True)
class Unary:
    """A unary operation, such as `~x` or the reduction `|x`.

    `op` is the operator, one of `~ ! - + | &`, where `|` and `&` are the reduction OR and
    AND. `x` is the operand.
    """
    loc: Loc
    op: str
    x: object


@dataclasses.dataclass(frozen=True)
class Binary:
    """A binary operation, such as `l + r` or `l == r`.

    `op` is the operator, one of `+ - & | ^ == != < <= > >= && ||`, and `l` and `r` are the
    operands.
    """
    loc: Loc
    op: str
    l: object
    r: object


@dataclasses.dataclass(frozen=True)
class Cond:
    """A conditional expression `c ? t : e`."""
    loc: Loc
    c: object
    t: object
    e: object


@dataclasses.dataclass(frozen=True)
class Concat:
    """A concatenation `{a, b, ...}`.

    `parts` holds the concatenated expressions, with the most significant first.
    """
    loc: Loc
    parts: Tuple


@dataclasses.dataclass(frozen=True)
class Repl:
    """A replication `{count{x}}`, which concatenates `count` copies of `x`."""
    loc: Loc
    count: object
    x: object


@dataclasses.dataclass(frozen=True)
class BitSel:
    """A bit-select `base[index]`, where `base` is the name of a signal or variable."""
    loc: Loc
    base: str
    index: object


@dataclasses.dataclass(frozen=True)
class PartSel:
    """A part-select `base[msb:lsb]`, where `base` is the name of a signal or variable."""
    loc: Loc
    base: str
    msb: object
    lsb: object


@dataclasses.dataclass(frozen=True)
class Cast:
    """A cast of the expression `x`, such as `T'(x)` or `signed'(x)`.

    In a cast to an integral type `T`, `to` is that type, a
    [`TypeSpec`][sv2lean.parametric_ir.TypeSpec]. In a cast that only changes the signedness,
    `to` is the string `'signed'` or `'unsigned'`.
    """
    loc: Loc
    to: object
    x: object


# Types ------------------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class TypeSpec:
    """An integral data type, such as `logic signed [W-1:0]`.

    `keyword` is the type keyword (`logic`, `bit`, `reg`, `int`, `integer`, `byte`,
    `shortint` or `longint`), or the empty string if the type has none, as in
    `parameter [3:0] P`. `signed` is True or False if the type says `signed` or `unsigned`,
    and None if it takes the keyword's default signedness. `dims` holds the packed
    dimensions, each a pair of expressions `(msb, lsb)`. `text` is the type as written.
    """
    loc: Loc
    keyword: str
    signed: Optional[bool]
    dims: Tuple
    text: str


# Statements -------------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class VarDecl:
    """A variable declaration, either in the module body or at the start of a block.

    `name` is the declared name and `type` its [`TypeSpec`][sv2lean.parametric_ir.TypeSpec].
    """
    loc: Loc
    name: str
    type: TypeSpec


@dataclasses.dataclass(frozen=True)
class Block:
    """A `begin ... end` block.

    `decls` holds the [`VarDecl`][sv2lean.parametric_ir.VarDecl]s of the variables that the
    block declares, and `stmts` the statements that follow them.
    """
    loc: Loc
    decls: Tuple
    stmts: Tuple


@dataclasses.dataclass(frozen=True)
class Assign:
    """A blocking assignment `lhs = rhs` or a nonblocking assignment `lhs <= rhs`.

    `lhs` is an [`Ident`][sv2lean.parametric_ir.Ident] or a
    [`BitSel`][sv2lean.parametric_ir.BitSel], and `nonblocking` tells which of the two kinds
    of assignment this is.
    """
    loc: Loc
    lhs: object
    rhs: object
    nonblocking: bool


@dataclasses.dataclass(frozen=True)
class If:
    """An `if` statement, with an optional `else` branch.

    `then` is the statement run when `cond` holds, and `els` the statement of the `else`
    branch, or None if there is none.
    """
    loc: Loc
    cond: object
    then: object
    els: object


@dataclasses.dataclass(frozen=True)
class ForDown:
    """A loop `for (int var = start; var >= 0; var--) body`, the only form of loop supported.

    `var` is the name of the loop variable, `start` its initial value and `body` the
    statement that the loop repeats. `header` is the text between the parentheses, as
    written, for error messages.
    """
    loc: Loc
    var: str
    start: object
    body: object
    header: str


@dataclasses.dataclass(frozen=True)
class Prop:
    """An immediate assertion, assumption or cover, at its point in a procedure.

    `flavor` is `assert`, `assume` or `cover`, and `expr` is the expression that is checked.
    `label` is the label written in the source, or else one generated from the location, and
    `labeled` tells which of the two it is.
    """
    loc: Loc
    flavor: str
    label: str
    expr: object
    labeled: bool


# Module items -----------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class ContAssign:
    """A continuous assignment `assign lhs = rhs`."""
    loc: Loc
    lhs: object
    rhs: object


@dataclasses.dataclass(frozen=True)
class AlwaysComb:
    """An `always_comb` block, whose statement is `body`."""
    loc: Loc
    body: object


@dataclasses.dataclass(frozen=True)
class AlwaysFF:
    """An `always_ff` block, `always_ff @(posedge clock [or (pos|neg)edge reset]) body`.

    `clock` is the name of the clock. `reset` is a pair of the name of the reset and its edge,
    `'posedge'` or `'negedge'`, or None if the block has no reset.
    """
    loc: Loc
    clock: str
    reset: Optional[Tuple]
    body: object


@dataclasses.dataclass(frozen=True)
class Initial:
    """An `initial` block, which may contain only immediate properties.

    `props` holds those properties, as [`Prop`][sv2lean.parametric_ir.Prop]s.
    """
    loc: Loc
    props: Tuple


@dataclasses.dataclass(frozen=True)
class Instance:
    """An instance, called `name`, of the module called `module`.

    Parameters and ports are connected by name. `params` holds a pair `(name, expr)` for each
    parameter that the instance sets. `conns` holds a pair `(port, expr)` for each port
    connection, where `expr` is None if the port is left open.
    """
    loc: Loc
    module: str
    name: str
    params: Tuple
    conns: Tuple


@dataclasses.dataclass(frozen=True)
class ConcurrentProp:
    """A concurrent assertion, assumption or cover. It is read and listed, but never
    translated.

    `flavor` is `assert`, `assume` or `cover`. `label` is the label written in the source, or
    else one generated from the line. `text` is the property as written.
    """
    loc: Loc
    flavor: str
    label: str
    text: str


@dataclasses.dataclass(frozen=True)
class Param:
    """A parameter, declared either in the module header or with `localparam`.

    `local` tells whether it is a local parameter. `type` is its
    [`TypeSpec`][sv2lean.parametric_ir.TypeSpec], or None if the parameter is implicitly
    typed. `default` is the expression of its default value, or None if it has none. `text`
    is the declaration as written.
    """
    loc: Loc
    name: str
    local: bool
    type: Optional[TypeSpec]
    default: object
    text: str


@dataclasses.dataclass(frozen=True)
class Port:
    """A port declared in the module header.

    `direction` is `input` or `output`, and `type` is the port's
    [`TypeSpec`][sv2lean.parametric_ir.TypeSpec].
    """
    loc: Loc
    name: str
    direction: str
    type: TypeSpec


@dataclasses.dataclass
class ParametricModule:
    """The AST of a module, the root of the tree.

    `name` is the module's name and `file` the path of the file that declares it, as given in
    source locations (relative to the `base` directory of
    [`Sources`][sv2lean.slang_source.Sources] if one was set). `imports` holds the package
    items it imports in its header, as written, such as `pkg::*`. `params` and `ports` hold the
    [`Param`][sv2lean.parametric_ir.Param]s and [`Port`][sv2lean.parametric_ir.Port]s of its
    header. `items` holds the items of its
    body, in source order: [`VarDecl`][sv2lean.parametric_ir.VarDecl],
    [`ContAssign`][sv2lean.parametric_ir.ContAssign],
    [`AlwaysComb`][sv2lean.parametric_ir.AlwaysComb],
    [`AlwaysFF`][sv2lean.parametric_ir.AlwaysFF], [`Initial`][sv2lean.parametric_ir.Initial],
    [`Instance`][sv2lean.parametric_ir.Instance],
    [`ConcurrentProp`][sv2lean.parametric_ir.ConcurrentProp], and a
    [`Param`][sv2lean.parametric_ir.Param] for each `localparam` of the body.
    """
    name: str
    loc: Loc
    file: str
    imports: List[str]
    params: List[Param]
    ports: List[Port]
    items: List[object]


def dump(value):
    """Return a JSON-ready form of a node of the AST, or of a list of nodes.

    Each node becomes a dictionary of its fields, plus the name of its class under the key
    `_`. The result is deterministic. `sv2lean translate` writes it to `ir/<module>.json`, for
    inspection only, and nothing reads it back.
    """
    if isinstance(value, Loc):
        return str(value)
    if dataclasses.is_dataclass(value):
        d = {'_': type(value).__name__}
        for f in dataclasses.fields(value):
            d[f.name] = dump(getattr(value, f.name))
        return d
    if isinstance(value, (list, tuple)):
        return [dump(v) for v in value]
    return value
