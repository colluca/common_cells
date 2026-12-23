# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Represent SVCore programs in Python, and print them as Lean.

SVCore is a subset of SystemVerilog defined in Lean. Its operations are operations of
SystemVerilog, such as `&`, `?:` or a part-select, and each is a Lean function whose body
states what the operation means. The functions are defined once, in
[`SVCore.lean`](https://github.com/pulp-platform/common_cells/blob/master/formal/sv2lean/lean/SVCore.lean),
and every translated module is written with them. This splits the translation into two steps
that can be reviewed separately: the [`Translator`][sv2lean.lower.Translator] only chooses an
SVCore operation for each SystemVerilog operation, and `SVCore.lean` alone says what the
operations mean. The [SVCore IR](../translation.md#svcore-ir) section of the
[Translation](../translation.md) page explains this with an example.

The classes in this module are the terms of an SVCore program. Most are operations, such as
[`Op2`][sv2lean.svcore.Op2], [`Mux`][sv2lean.svcore.Mux] or [`Slice`][sv2lean.svcore.Slice].
The others are plain Lean constructs that hold the operations together and carry no meaning of
their own, such as a `let` ([`Let`][sv2lean.svcore.Let]), a structure
([`Mk`][sv2lean.svcore.Mk]) or the call of a child module ([`Call`][sv2lean.svcore.Call]).
Widths are Lean terms that may depend on the parameters, such as [`WNum`][sv2lean.svcore.WNum]
and [`WRef`][sv2lean.svcore.WRef]. Every width and every type, such as
[`TBv`][sv2lean.svcore.TBv], returns its Lean text from its method `lean`.

[`program`][sv2lean.svcore.program] prints a program as Lean, and [`dce`][sv2lean.svcore.dce]
removes the bindings of a program that nothing reads.
"""

import dataclasses

# Widths -------------------------------------------------------------------------------------


@dataclasses.dataclass(frozen=True)
class WNum:
    """A width that is the known number `n`."""
    n: int

    def lean(self):
        return str(self.n)


@dataclasses.dataclass(frozen=True)
class WRef:
    """A width given as the text of a Lean `Nat` term, such as `W_a_i p`.

    The term in `text` may be a single name or an application.
    """
    text: str

    def lean(self):
        return self.text


@dataclasses.dataclass(frozen=True)
class _WMax:
    """A width that is the larger of the widths `a` and `b`, written `max a b` in Lean."""
    a: object
    b: object

    def lean(self):
        return 'max {} {}'.format(atom(self.a), atom(self.b))


@dataclasses.dataclass(frozen=True)
class _WAdd:
    """A width that is the sum of the widths `a` and `b`, written `a + b` in Lean."""
    a: object
    b: object

    def lean(self):
        return '{} + {}'.format(atom(self.a), atom(self.b))


@dataclasses.dataclass(frozen=True)
class _WMul:
    """A width that is the product of the widths `a` and `b`, written `a * b` in Lean."""
    a: object
    b: object

    def lean(self):
        return '{} * {}'.format(atom(self.a), atom(self.b))


def atom(w):
    """Return a width as Lean text, in parentheses unless it is a single token."""
    text = w.lean()
    if isinstance(w, WNum) or (isinstance(w, WRef) and ' ' not in text):
        return text
    return '(' + text + ')'


def wmax(a, b):
    """Return the larger of two widths.

    The result is simplified when both widths are equal or both are numbers. Widths are
    simplified only by such syntactic rules, so every simplification is exact.
    """
    if a == b:
        return a
    if isinstance(a, WNum) and isinstance(b, WNum):
        return WNum(max(a.n, b.n))
    return _WMax(a, b)


def _wadd(a, b):
    """Return the sum of two widths, computed directly when both are numbers."""
    if isinstance(a, WNum) and isinstance(b, WNum):
        return WNum(a.n + b.n)
    return _WAdd(a, b)


# Types --------------------------------------------------------------------------------------


@dataclasses.dataclass(frozen=True)
class TBv:
    """The type of a bit vector of width `w`, written `BitVec w` in Lean."""
    w: object

    def lean(self):
        return 'BitVec {}'.format(atom(self.w))


@dataclasses.dataclass(frozen=True)
class _TPair:
    """The type of a pair whose first element has type `a` and second element has type `b`.

    Tuples are built from nested pairs.
    """
    a: object
    b: object

    def lean(self):
        return '{} × {}'.format(_vt_atom(self.a), self.b.lean())


@dataclasses.dataclass(frozen=True)
class _TUnit:
    """The type of the empty tuple."""
    def lean(self):
        return 'Unit'


@dataclasses.dataclass(frozen=True)
class TNamed:
    """A Lean type given as text, such as `Outputs p` or `Gen.mask.Props (i_mask.params p)`."""
    text: str

    def lean(self):
        return self.text


def _vt_atom(t):
    """Return the type `t` as Lean text, in parentheses if it is a pair type."""
    s = t.lean()
    return '(' + s + ')' if isinstance(t, _TPair) else s


def tuple_type(types):
    """Return the type of a tuple whose elements have the given `types`.

    The tuple is nested to the right, as in [`tuple_term`][sv2lean.svcore.tuple_term]. A
    single type is returned as is, and an empty list gives the type of the empty tuple.
    """
    if not types:
        return _TUnit()
    if len(types) == 1:
        return types[0]
    return _TPair(types[0], tuple_type(types[1:]))


# Terms --------------------------------------------------------------------------------------

class Term:
    """The base class of the terms of an SVCore program.

    Every term has a type in its attribute `ty`, such as a [`TBv`][sv2lean.svcore.TBv] for a
    bit vector or a [`TNamed`][sv2lean.svcore.TNamed] for a Lean structure. Most terms compute
    their type from their fields: a [`Concat`][sv2lean.svcore.Concat] is as wide as its two
    operands together, and a [`Let`][sv2lean.svcore.Let] has the type of its body.
    """
    ty = None


@dataclasses.dataclass(eq=False)
class Var(Term):
    """A variable called `name`, of type `ty`.

    A variable is bound by a [`Let`][sv2lean.svcore.Let] or a loop, or it is an input of the
    program.
    """
    name: str
    ty: object


@dataclasses.dataclass(eq=False)
class Let(Term):
    """A `let` binding, which binds `name` to the value of `e` within `body`."""
    e: Term
    name: str
    body: Term

    @property
    def ty(self):
        return self.body.ty


@dataclasses.dataclass(eq=False)
class Const(Term):
    """A constant bit vector of width `w`.

    Its value `v` is an int, or the string `'ones'` for the value with all bits set.
    """
    w: object
    v: object

    @property
    def ty(self):
        return TBv(self.w)


@dataclasses.dataclass(eq=False)
class Lit(Term):
    """A value that is known statically, such as a parameter, given as the text of a Lean
    term of type `BitVec w`.
    """
    text: str
    w: object

    @property
    def ty(self):
        return TBv(self.w)


@dataclasses.dataclass(eq=False)
class Resize(Term):
    """The value of `x` resized to `w` bits.

    The value is truncated or extended, with sign extension if `signed` is true and zero
    extension otherwise. `widening` marks a resize that SV sizing makes to extend an operand
    to the width of its context, which is at least as wide as the operand.
    """
    w: object
    x: Term
    signed: bool = False
    widening: bool = False

    @property
    def ty(self):
        return TBv(self.w)


@dataclasses.dataclass(eq=False)
class Op1(Term):
    """A unary SVCore operation on the operand `x`.

    The operation `op` is the name of its function in `SVCore.Op`. Currently it is always
    `not`.
    """
    op: str
    x: Term

    @property
    def ty(self):
        return self.x.ty


_CMP = ('eq', 'ult', 'ule', 'slt', 'sle')


@dataclasses.dataclass(eq=False)
class Op2(Term):
    """A binary SVCore operation on the operands `x` and `y`, which have the same width.

    The operation `op` is the name of its function in `SVCore.Op`, e.g., `and`, `or`,
    `xor`, `add`, `sub`, `eq`, `ult`, `ule`, `slt` and `sle`. A
    comparison returns one bit, and the other operations return a value of the width of the
    operands.
    """
    op: str
    x: Term
    y: Term

    @property
    def ty(self):
        return TBv(WNum(1)) if self.op in _CMP else self.x.ty


@dataclasses.dataclass(eq=False)
class Mux(Term):
    """A multiplexer that gives `t` if the one-bit condition `c` is 1, and `e` otherwise."""
    c: Term
    t: Term
    e: Term

    @property
    def ty(self):
        return self.t.ty


@dataclasses.dataclass(eq=False)
class Concat(Term):
    """The concatenation `{x, y}`, with `x` in the most significant bits."""
    x: Term
    y: Term

    @property
    def ty(self):
        return TBv(_wadd(self.x.ty.w, self.y.ty.w))


@dataclasses.dataclass(eq=False)
class Slice(Term):
    """The `len` bits of `x` that start at bit `lo`.

    `lo` is the text of a Lean `Nat` term, and `len` is a width.
    """
    lo: str
    len: object
    x: Term

    @property
    def ty(self):
        return TBv(self.len)


@dataclasses.dataclass(eq=False)
class Replicate(Term):
    """The replication `{n{x}}`, which repeats `x` `n` times.

    `n` is the text of a Lean `Nat` term.
    """
    n: str
    x: Term

    @property
    def ty(self):
        return TBv(_WMul(self.x.ty.w, WRef(self.n)))


@dataclasses.dataclass(eq=False)
class BitRead(Term):
    """A read of bit `i` of `x`, where the index `i` is a term known only at run time.

    `signed` tells whether the index is signed.
    """
    signed: bool
    x: Term
    i: Term

    @property
    def ty(self):
        return TBv(WNum(1))


@dataclasses.dataclass(eq=False)
class BitWrite(Term):
    """A write of the one-bit value `b` to bit `i` of `x`, where the index `i` is a term known
    only at run time.

    `signed` tells whether the index is signed. As in SystemVerilog, a write to an index out
    of range leaves `x` unchanged.
    """
    signed: bool
    x: Term
    i: Term
    b: Term

    @property
    def ty(self):
        return self.x.ty


@dataclasses.dataclass(eq=False)
class _Unit(Term):
    """The empty tuple, `()`."""

    @property
    def ty(self):
        return _TUnit()


@dataclasses.dataclass(eq=False)
class _Pair(Term):
    """The pair `(x, y)`, from which tuples are built."""
    x: Term
    y: Term

    @property
    def ty(self):
        return _TPair(self.x.ty, self.y.ty)


@dataclasses.dataclass(eq=False)
class _Fst(Term):
    """The first element of the pair `x`."""
    x: Term

    @property
    def ty(self):
        return self.x.ty.a


@dataclasses.dataclass(eq=False)
class _Snd(Term):
    """The second element of the pair `x`."""
    x: Term

    @property
    def ty(self):
        return self.x.ty.b


@dataclasses.dataclass(eq=False)
class Mk(Term):
    """A value of the structure type `ty`, built from the terms in `fields` in order.

    It is written `⟨a, b⟩` in Lean.
    """
    fields: list
    ty: object = None


@dataclasses.dataclass(eq=False)
class Field(Term):
    """The field `name` of the structure value `x`, written `x.name` in Lean.

    `ty` is the type of the field.
    """
    x: Term
    name: str
    ty: object = None


@dataclasses.dataclass(eq=False)
class ForDown(Term):
    """A loop that applies `body` `n` times, starting from the state `init`.

    `n` is the text of a Lean `Nat` term. `body` is a term that computes the next state from
    the 32-bit loop index, called `k`, and the current state, called `s`. The index counts
    down from `n - 1` to 0.
    """
    n: str
    init: Term
    k: str
    s: str
    body: Term

    @property
    def ty(self):
        return self.init.ty


@dataclasses.dataclass(eq=False)
class Call(Term):
    """A call to the `run` function of a child module.

    `run` is the Lean name of that function, such as `Gen.cc_binary_to_gray.run`, and
    `params` is the text of a Lean term for the parameters of the child. The call applies
    `run` to `params` and to the [`Var`][sv2lean.svcore.Var] terms in `inputs` and in
    `choices`, which are the inputs of the child and the values that its SV source leaves
    undefined (see [choices](../translation.md#procedural-code-and-choices)). `ty` is the
    type of the result.
    """
    run: str
    params: str
    inputs: list
    choices: list
    ty: object = None


def tuple_term(terms):
    """Build a tuple from a list of terms.

    The tuple is nested to the right, `(a, (b, c))`. A single term is returned as is, and an
    empty list gives `()`.
    """
    if not terms:
        return _Unit()
    if len(terms) == 1:
        return terms[0]
    return _Pair(terms[0], tuple_term(terms[1:]))


def project(t, n, i):
    """Return the term for element `i` of the tuple `t`, which has `n` elements.

    The tuple must be nested to the right, as built by
    [`tuple_term`][sv2lean.svcore.tuple_term].
    """
    for _ in range(i):
        t = _Snd(t)
    return _Fst(t) if i < n - 1 else t


def width(t):
    """Return the width of a bit-vector term."""
    return t.ty.w


# The printer --------------------------------------------------------------------------------

def program(t, names=None, indent=0):
    """Print the term `t` as Lean, and return the text.

    Each SVCore operation is printed as the `SVCore.Op` function that defines it, in
    [`SVCore.lean`](https://github.com/pulp-platform/common_cells/blob/master/formal/sv2lean/lean/SVCore.lean).
    The rest is printed with Lean's own constructs, which are a `let` per binding on a line of
    its own, tuples, structures, and the `run` of a child module. The printer gives no meaning
    to an operation, it only names it. The implementation in
    [`SVCore.lean`](https://github.com/pulp-platform/common_cells/blob/master/formal/sv2lean/lean/SVCore.lean) denotes its meaning.

    `names` maps the variables that `t` reads but does not bind, such as the inputs and choices
    of a module, to the Lean terms printed in their place. In a module's `run`, for example, the
    input `a_i` is printed as `i.a_i`, its field in the structure of the inputs. A variable not
    in `names` is printed as its own name. `indent` is the number of spaces before each line.
    """
    names = names or {}
    pad = ' ' * indent
    if isinstance(t, Let):
        return '{}let {} := {}\n{}'.format(pad, t.name, _r(t.e, names, indent + 2),
                                            program(t.body, names, indent))
    return pad + _r(t, names, indent)


def _r(t, n, ind):
    """Return the Lean text of the term `t`, with the names `n` and the indentation `ind` that
    [`program`][sv2lean.svcore.program] takes.
    """
    if isinstance(t, Var):
        return n.get(t.name, t.name)
    if isinstance(t, Let):
        return '\n' + program(t, n, ind + 2)
    if isinstance(t, Const):
        w = atom(t.w)
        v = '(2 ^ {} - 1)'.format(w) if t.v == 'ones' else str(t.v)
        return 'Op.const {} {}'.format(w, v)
    if isinstance(t, Lit):
        return _nat(t.text)
    if isinstance(t, Resize):
        return 'Op.{} {} {}'.format('sresize' if t.signed else 'resize', atom(t.w),
                                    _ra(t.x, n, ind))
    if isinstance(t, Op1):
        return 'Op.{} {}'.format(t.op, _ra(t.x, n, ind))
    if isinstance(t, Op2):
        return 'Op.{} {} {}'.format(t.op, _ra(t.x, n, ind), _ra(t.y, n, ind))
    if isinstance(t, Mux):
        return 'Op.mux {} {} {}'.format(_ra(t.c, n, ind), _ra(t.t, n, ind), _ra(t.e, n, ind))
    if isinstance(t, Concat):
        return 'Op.concat {} {}'.format(_ra(t.x, n, ind), _ra(t.y, n, ind))
    if isinstance(t, Slice):
        return 'Op.slice {} {} {}'.format(_nat(t.lo), atom(t.len), _ra(t.x, n, ind))
    if isinstance(t, Replicate):
        return 'Op.replicate {} {}'.format(_nat(t.n), _ra(t.x, n, ind))
    if isinstance(t, BitRead):
        return 'Op.bitRead {} {} {}'.format(_b(t.signed), _ra(t.x, n, ind), _ra(t.i, n, ind))
    if isinstance(t, BitWrite):
        return 'Op.bitWrite {} {} {} {}'.format(_b(t.signed), _ra(t.x, n, ind),
                                                _ra(t.i, n, ind), _ra(t.b, n, ind))
    if isinstance(t, _Unit):
        return '()'
    if isinstance(t, _Pair):
        return '({}, {})'.format(_r(t.x, n, ind), _r(t.y, n, ind))
    if isinstance(t, _Fst):
        return '{}.1'.format(_ra(t.x, n, ind))
    if isinstance(t, _Snd):
        return '{}.2'.format(_ra(t.x, n, ind))
    if isinstance(t, Mk):
        return '⟨{}⟩'.format(', '.join(_r(x, n, ind) for x in t.fields))
    if isinstance(t, Field):
        return '{}.{}'.format(_ra(t.x, n, ind), t.name)
    if isinstance(t, ForDown):
        return '(Op.forDown {} {} fun ({} : BitVec 32) ({} : {}) =>\n{})'.format(
            _nat(t.n), _ra(t.init, n, ind), t.k, t.s, t.init.ty.lean(),
            program(t.body, n, ind + 4))
    if isinstance(t, Call):
        ins = ', '.join(n.get(v.name, v.name) for v in t.inputs)
        chs = ', '.join(n.get(v.name, v.name) for v in t.choices)
        return '{} {} ⟨{}⟩ ⟨{}⟩'.format(t.run, _nat(t.params), ins, chs)
    raise TypeError(t)


def _b(b):
    """Return a Python bool as a Lean `Bool` literal."""
    return 'true' if b else 'false'


def _nat(text):
    """Return the text of a Lean term, in parentheses unless it is atomic."""
    return text if ' ' not in text else '(' + text + ')'


def _ra(t, n, ind):
    """Return the Lean text of the term `t` like `_r`, in parentheses unless it is atomic."""
    s = _r(t, n, ind)
    if ' ' not in s:
        return s
    return s if _wrapped(s) else '(' + s + ')'


def _wrapped(s):
    """Return whether `s` is a single parenthesized group, that is, whether its first `(`
    closes at its last character.
    """
    if not s.startswith('('):
        return False
    depth = 0
    for i, ch in enumerate(s):
        if ch in '(⟨':
            depth += 1
        elif ch in ')⟩':
            depth -= 1
            if depth == 0:
                return i == len(s) - 1
    return False


# Dead bindings ------------------------------------------------------------------------------

def _free_vars(t):
    """Return the names of the variables that `t` uses but does not bind itself."""
    if isinstance(t, Var):
        return {t.name}
    if isinstance(t, Let):
        return _free_vars(t.e) | (_free_vars(t.body) - {t.name})
    if isinstance(t, ForDown):
        return _free_vars(t.init) | (_free_vars(t.body) - {t.k, t.s})
    if isinstance(t, Call):
        return {v.name for v in t.inputs + t.choices}
    if isinstance(t, Mk):
        return set().union(*(_free_vars(x) for x in t.fields))
    out = set()
    for f in dataclasses.fields(t):
        v = getattr(t, f.name)
        if isinstance(v, Term):
            out |= _free_vars(v)
    return out


def dce(t):
    """Eliminate dead code: return the term `t` without the `let` bindings that nothing reads.

    Programs are pure, so removing these bindings does not change their value. The bindings
    in bound values and in the bodies of loops are removed as well.
    """
    if isinstance(t, Let):
        body = dce(t.body)
        if t.name not in _free_vars(body):
            return body
        return Let(dce(t.e), t.name, body)
    if isinstance(t, ForDown):
        return ForDown(t.n, dce(t.init), t.k, t.s, dce(t.body))
    return t
