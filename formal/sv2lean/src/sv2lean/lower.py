# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Translate the AST of each module into a Lean module, built from
[SVCore](../translation.md#svcore-ir) terms.

[`Translator`][sv2lean.lower.Translator] translates a top module and the modules it
instantiates, starting from the AST that the [`Reader`][sv2lean.slang_source.Reader]
builds for it (its node classes are defined in [`parametric_ir`][sv2lean.parametric_ir]). The
program of each module is built from the terms of [`svcore`][sv2lean.svcore] and printed as Lean.
Parameters stay symbolic throughout, so each Lean module describes its SystemVerilog module for
all parameter values.

The result for each module is a [`ModuleOut`][sv2lean.lower.ModuleOut], which holds the text of
the Lean module and what the later stages need to know about it, such as its ports, choices and
properties ([`PropInfo`][sv2lean.lower.PropInfo]). The [Translation](../translation.md) page
describes the translation rules with an example.
"""

import dataclasses
from typing import List, Optional

from . import parametric_ir as ir
from . import svcore as sc
from .diagnostics import TranslationError, invalid, unsupported

# The width of an unbased unsized literal such as '1, which takes the width of its context.
_FILL = 'fill'

_INT_TYPES = {'int': 32, 'integer': 32, 'byte': 8, 'shortint': 16, 'longint': 64}
_BIT_TYPES = ('logic', 'bit', 'reg')

_LEAN_KEYWORDS = {
    'fun', 'let', 'in', 'if', 'then', 'else', 'do', 'by', 'at', 'from', 'have', 'show', 'match',
    'with', 'end', 'open', 'import', 'namespace', 'section', 'variable', 'universe', 'def',
    'theorem', 'lemma', 'abbrev', 'structure', 'class', 'instance', 'where', 'deriving',
    'mutual', 'private', 'protected', 'partial', 'unsafe', 'noncomputable', 'example', 'axiom',
    'inductive', 'return', 'for', 'unless', 'try', 'catch', 'finally', 'break', 'continue',
    'mut', 'calc', 'suffices', 'obtain', 'nomatch', 'nofun', 'local', 'scoped', 'attribute',
    'macro', 'syntax', 'notation', 'infix', 'infixl', 'infixr', 'prefix', 'postfix', 'Type',
    'Sort', 'Prop', 'true', 'false', 'opaque', 'omit', 'include', 'export', 'this'}

# Names the generated namespace of a module uses for its own definitions.
_RESERVED = {'Params', 'Inputs', 'Choices', 'Outputs', 'Props', 'Result', 'State', 'run', 'wf',
             'next', 'output', 'prop', 'prove_objective', 'cover_objective', 'witness_objective',
             'p', 'i', 'c', 'SVCore', 'Gen', 'BitVec', 'Nat', 'max', 'Op'}


def _lean_ident(name):
    """Return the Lean identifier for a SystemVerilog name, quoted in `«»` if Lean needs it."""
    if name in _LEAN_KEYWORDS or not name.replace('_', 'a').isalnum() or name[0].isdigit() or \
            name.startswith('_'):
        return '«{}»'.format(name)
    return name


class _Names:
    """A set of Lean names in use within one scope, which hands out new unique names."""

    def __init__(self, used=()):
        """Start with the names in `used` already taken."""
        self.used = set(used)

    def fresh(self, base):
        """Return a new name based on `base` and mark it as used.

        If `base` is already taken (or is a Lean keyword), a suffix `_1`, `_2`, ... is added.
        """
        base = base.replace('$', '_')
        name, n = base, 0
        while name in self.used or name in _LEAN_KEYWORDS:
            n += 1
            name = '{}_{}'.format(base, n)
        self.used.add(name)
        return name


@dataclasses.dataclass(frozen=True)
class _SVT:
    """The type of a SystemVerilog value.

    `w` is its width, a width of `svcore` or `_FILL` for an unbased unsized literal, and
    `signed` says whether it is signed.
    """
    w: object
    signed: bool


def _wterm(desc, pt, local=None):
    """Return the width that a width descriptor gives for the parameters `pt`.

    `desc` is a descriptor made by `_ModuleLowering.width_ref` for a port or choice of an
    instantiated module, and `pt` is a Lean term for the parameters of that instance.
    `local`, if given, is a function that gives the same width from a term for the parameters
    of the module that makes the instance, with fully qualified names. It is attached to the
    returned width, so that this module can describe the width to its own parent in turn.
    """
    if desc[0] == 'num':
        return sc.WNum(desc[1])
    w = sc.WRef(desc[1](pt))
    if local is not None:
        object.__setattr__(w, 'exported', local)
    return w


@dataclasses.dataclass
class _Range:
    """A declared packed range `[msb:lsb]`.

    `msb` and `lsb` are Lean terms of type `BitVec 32` for the bounds, over the parameters
    `p`. `lsb_zero` says whether the least significant bound is the literal 0.
    """
    msb: str
    lsb: str
    lsb_zero: bool


@dataclasses.dataclass
class _Signal:
    """A signal of a module, or a variable in procedural code.

    `name` is its SystemVerilog name and `kind` is one of `input`, `output`, `var`, `local`
    (a variable declared in a block) and `loopvar`. `svt` is its type, a `_SVT`, and `range`
    its declared packed range, a `_Range`, or None if it has none. `width_ref` describes its
    width so that a parent module can name it, as `_ModuleLowering.width_ref` returns it, and
    `loc` is its source location.
    """
    name: str
    kind: str
    svt: _SVT
    range: Optional[_Range]
    width_ref: object
    loc: object


@dataclasses.dataclass
class PropInfo:
    """A property of a module, or of an instance inside it."""

    path: tuple
    """The names of the instances from the module down to the one that declares the property,
    empty for the module's own properties."""
    label: str
    """The property's label."""
    flavor: str
    """The kind of the property: `assert`, `assume` or `cover`."""
    static: bool
    """Whether the property reads only parameters, as one in an `initial` block does."""
    accessor: str
    """The Lean name, in the module's namespace, of the definition that gives the property's
    value, 1 if it holds. It is a function of the parameters `p` for a static property, and of
    `p`, the inputs `i` and the choices `c` otherwise."""
    loc: str
    """The property's source location."""
    text: str
    """The property's expression, as SystemVerilog text."""
    labeled: bool = True
    """Whether the label was written in the source, rather than generated."""
    field: tuple = ()
    """For a property that is not static, the path of fields to its value in the module's
    `Props` structure."""


@dataclasses.dataclass
class ModuleOut:
    """The translation of one module, and what the later stages need to know about it.

    Several attributes describe a width, as `('num', n)` for a number `n`, or as `('fn', f)`,
    where `f` builds the Lean term of the width from a Lean term for the module's parameters.
    """

    name: str
    """The module's SystemVerilog name."""
    loc: str
    """The module's source location."""
    ir: object
    """The AST of the module that was translated."""
    ns: str
    """The Lean namespace of the module's definitions, `Gen.<module>`."""
    lean_module: str
    """The name of the Lean module that holds the definitions."""
    text: str
    """The Lean source of the module."""
    sourcemap: dict
    """Maps the name of each generated Lean definition to the source location it comes from."""
    deps: list
    """The names of the modules that the module instantiates."""

    params: list
    """The public parameters, each as (SystemVerilog name, Lean field, SystemVerilog type as
    written, Lean type)."""
    param_svts: list
    """The public parameters as a module that instantiates this one reads them, each as
    (SystemVerilog name, Lean field, SystemVerilog type as written, Lean type, `_SVT`)."""
    param_defaults: dict
    """Maps the SystemVerilog name of each parameter to the Lean term of its default value. A
    parameter is missing if it has no default, or if its default reads another name."""
    inputs: list
    """The input ports, each as (SystemVerilog name, Lean field, width), in the order in which
    the program takes them."""
    outputs: list
    """The output ports, each as (SystemVerilog name, Lean field, width)."""
    port_svts: dict
    """Maps the SystemVerilog name of each port to its `_SVT`."""
    choices: list
    """The values that SystemVerilog leaves undefined, such as the value of a variable that an
    `always_comb` block reads before assigning it. The program takes them as extra inputs, and
    each is listed as (Lean field, width, description)."""

    sequential: bool
    """Whether the module has an `always_ff` block."""
    registers: list
    """The registers of a sequential module, each as (SystemVerilog name, Lean name, width)."""
    clock: Optional[str]
    """The name of the clock of a sequential module."""

    props: List[PropInfo]
    """The properties of the module and of its instances, each a
    [`PropInfo`][sv2lean.lower.PropInfo]."""
    untranslated: list
    """The concurrent properties of the module, which are listed but not translated."""
    wf: list
    """The obligations of the module, each as (Lean proposition, source location or None,
    explanation)."""


# Expressions --------------------------------------------------------------------------------

class _Entry:
    """What a name denotes in an expression."""

    def __init__(self, term, svt, rng=None, signal=None):
        """Record that the name reads the `svcore` term `term`, of type `svt` (an `_SVT`).

        `rng` is the declared packed range of the name, a `_Range`, and `signal` is the
        `_Signal` it reads. Both are None for a name that has none, such as a parameter.
        """
        self.term, self.svt, self.rng, self.signal = term, svt, rng, signal


class _ExprLowering:
    """Translate SystemVerilog expressions into `svcore` terms, following SystemVerilog's
    sizing rules.

    The translator first works out the type of an expression bottom-up, then generates it at
    the width and signedness of its context, with every extension (`resize` for zero
    extension, `sresize` for sign extension) and truncation made explicit. Widths are symbolic
    `Nat` terms over the parameters, combined with `max`. The rules are described in [Sizing
    and signedness](../translation.md#sizing-and-signedness).
    """

    def __init__(self, mod, env, loops=(), static=False):
        """Create a translator for the expressions of the module that `mod` translates, a
        `_ModuleLowering`.

        `env` looks up the names in an expression: it is a function from a name and a source
        location to an `_Entry`. The caller chooses what it gives, e.g. the current values of
        the signals in driver code, the loop variables inside a loop, or only the parameters
        where the expression must be static. `mod` receives the static definitions and the
        obligations that the translation makes. `loops` are the loops around the expression,
        as `_Loop`s, outermost first, which the obligations of dynamic reads quantify over.
        `static` records that the expression must be static, and is not otherwise used.
        """
        self.mod, self.env, self.loops, self.static = mod, env, list(loops), static

    # Types ---------------------------------------------------------------------------------

    def selftype(self, e):
        """Return the type that SystemVerilog gives `e` on its own, without its context."""
        if isinstance(e, ir.Ident):
            return self.env(e.name, e.loc).svt
        if isinstance(e, ir.IntLit):
            return _SVT(sc.WNum(e.width or 32), e.signed)
        if isinstance(e, ir.Fill):
            return _SVT(_FILL, False)
        if isinstance(e, ir.Unary):
            if e.op in ('~', '-', '+'):
                return self.selftype(e.x)
            return _SVT(sc.WNum(1), False)
        if isinstance(e, ir.Binary):
            if e.op in ('+', '-', '&', '|', '^'):
                a, b = self.selftype(e.l), self.selftype(e.r)
                return _SVT(_wmax(a.w, b.w), a.signed and b.signed)
            return _SVT(sc.WNum(1), False)
        if isinstance(e, ir.Cond):
            a, b = self.selftype(e.t), self.selftype(e.e)
            return _SVT(_wmax(a.w, b.w), a.signed and b.signed)
        if isinstance(e, (ir.Concat, ir.Repl, ir.BitSel, ir.PartSel, ir.Cast)):
            return self.value(e)[1]
        raise unsupported(getattr(e, 'loc', None), 'expression {}'.format(type(e).__name__))

    # Values --------------------------------------------------------------------------------

    def gen(self, e, w, signed):
        """Return the term of `e` evaluated at the width `w` of its context, which is at least
        its own width, in an expression whose signedness is `signed`."""
        if isinstance(e, ir.Binary) and e.op in ('+', '-', '&', '|', '^'):
            op = {'+': 'add', '-': 'sub', '&': 'and', '|': 'or', '^': 'xor'}[e.op]
            return sc.Op2(op, self.gen(e.l, w, signed), self.gen(e.r, w, signed))
        if isinstance(e, ir.Unary) and e.op == '~':
            return sc.Op1('not', self.gen(e.x, w, signed))
        if isinstance(e, ir.Unary) and e.op == '-':
            return sc.Op2('sub', sc.Const(w, 0), self.gen(e.x, w, signed))
        if isinstance(e, ir.Unary) and e.op == '+':
            return self.gen(e.x, w, signed)
        if isinstance(e, ir.Cond):
            return sc.Mux(self.cond(e.c), self.gen(e.t, w, signed), self.gen(e.e, w, signed))
        if isinstance(e, ir.Fill):
            return sc.Const(w, 'ones' if e.bit else 0)
        t, svt = self.value(e)
        return _extend(t, svt.w, w, signed)

    def value(self, e):
        """Return the term and the type (an `_SVT`) of `e`, at its own width."""
        if isinstance(e, ir.Ident):
            entry = self.env(e.name, e.loc)
            return entry.term, entry.svt
        if isinstance(e, ir.IntLit):
            return sc.Const(sc.WNum(e.width or 32), e.value), \
                _SVT(sc.WNum(e.width or 32), e.signed)
        if isinstance(e, ir.Fill):
            return sc.Const(sc.WNum(1), e.bit), _SVT(sc.WNum(1), False)
        if isinstance(e, ir.Binary) and e.op in ('==', '!=', '<', '<=', '>', '>='):
            a, b = self.selftype(e.l), self.selftype(e.r)
            w = _wmax(a.w, b.w)
            w = sc.WNum(1) if w == _FILL else w
            signed = a.signed and b.signed
            x, y = self.gen(e.l, w, signed), self.gen(e.r, w, signed)
            if e.op == '==':
                t = sc.Op2('eq', x, y)
            elif e.op == '!=':
                t = sc.Op1('not', sc.Op2('eq', x, y))
            else:
                lt, le = ('slt', 'sle') if signed else ('ult', 'ule')
                t = {'<': sc.Op2(lt, x, y), '<=': sc.Op2(le, x, y), '>': sc.Op2(lt, y, x),
                     '>=': sc.Op2(le, y, x)}[e.op]
            return t, _SVT(sc.WNum(1), False)
        if isinstance(e, ir.Binary) and e.op in ('&&', '||'):
            return sc.Op2('and' if e.op == '&&' else 'or', self.cond(e.l), self.cond(e.r)), \
                _SVT(sc.WNum(1), False)
        if isinstance(e, ir.Unary) and e.op == '!':
            t, svt = self.value(e.x)
            if svt.w == sc.WNum(1):
                return sc.Op1('not', t), _SVT(sc.WNum(1), False)
            return sc.Op2('eq', t, sc.Const(svt.w, 0)), _SVT(sc.WNum(1), False)
        if isinstance(e, ir.Unary) and e.op == '|':
            return self.cond(e.x), _SVT(sc.WNum(1), False)
        if isinstance(e, ir.Unary) and e.op == '&':
            t, svt = self.value(e.x)
            return sc.Op2('eq', t, sc.Const(svt.w, 'ones')), _SVT(sc.WNum(1), False)
        if isinstance(e, ir.Concat):
            terms = []
            for part in e.parts:
                if isinstance(part, ir.Fill):
                    raise invalid(part.loc, 'unbased unsized literal in a concatenation')
                terms.append(self.value(part)[0])
            t = terms[0]
            for nxt in terms[1:]:
                t = sc.Concat(t, nxt)
            return t, _SVT(t.ty.w, False)
        if isinstance(e, ir.Repl):
            if isinstance(e.x, ir.Fill):
                raise invalid(e.x.loc, 'unbased unsized literal in a replication')
            n = self.mod.static_count(e.count, e.loc)
            t = sc.Replicate(n, self.value(e.x)[0])
            return t, _SVT(t.ty.w, False)
        if isinstance(e, ir.BitSel):
            return self.bit_select(e), _SVT(sc.WNum(1), False)
        if isinstance(e, ir.PartSel):
            t = self.part_select(e)
            return t, _SVT(t.ty.w, False)
        if isinstance(e, ir.Cast):
            t, svt = self.value(e.x) if isinstance(e.to, str) else (None, None)
            if e.to == 'signed':
                return t, _SVT(svt.w, True)
            if e.to == 'unsigned':
                return t, _SVT(svt.w, False)
            target = self.mod.svtype(e.to, 'cast')[0]
            return self.convert(e.x, target), target
        if isinstance(e, (ir.Binary, ir.Unary, ir.Cond)):
            svt = self.selftype(e)
            w = sc.WNum(1) if svt.w == _FILL else svt.w
            return self.gen(e, w, svt.signed), _SVT(w, svt.signed)
        raise unsupported(getattr(e, 'loc', None), 'expression {}'.format(type(e).__name__))

    def cond(self, e):
        """Return the one-bit term of `e` used as a condition, which is 1 if `e` is not zero."""
        t, svt = self.value(e)
        if svt.w == sc.WNum(1):
            return t
        return sc.Op1('not', sc.Op2('eq', t, sc.Const(svt.w, 0)))

    def convert(self, e, target):
        """Return the term of `e` assigned to a value of type `target`, an `_SVT`.

        As in SystemVerilog, `e` is evaluated at the larger of its own width and the target's,
        then truncated to the target's width.
        """
        own = self.selftype(e)
        if own.w == _FILL:
            return self.gen(e, target.w, False)
        w = _wmax(own.w, target.w)
        return _truncate(self.gen(e, w, own.signed), target.w)

    # Selects -------------------------------------------------------------------------------

    def _base(self, name, loc):
        """Look up the name `name` that a select reads, which must have a declared range."""
        entry = self.env(name, loc)
        if entry.rng is None:
            raise unsupported(loc, 'select of {}, which has no declared packed range'.format(
                name))
        return entry

    def part_select(self, e):
        """Translate a part-select `x[msb:lsb]` with constant bounds.

        The bounds become Lean definitions over the parameters. The select is translated only
        for a descending range, so this also records the obligation `partSelectOk` that both
        ranges descend and that the selected bits lie within the declared range of `x`.
        """
        entry = self._base(e.base, e.loc)
        msb = self.mod.static_bv32(e.msb, 'the bound', 'msb_{}_sel'.format(e.base))
        lsb = self.mod.static_bv32(e.lsb, 'the bound', 'lsb_{}_sel'.format(e.base))
        rng = entry.rng
        self.mod.obligation('partSelectOk {} {} {} {}'.format(
            _arg(rng.msb), _arg(rng.lsb), _arg(msb), _arg(lsb)), e.loc,
            'the part-select {}[...] lies in the declared range'.format(e.base))
        lo = self.mod.slice_lo(rng.lsb, lsb)
        w = self.mod.width_def(msb, lsb, '{}_sel'.format(e.base), '{}[{}:{}]'.format(
            e.base, _text(e.msb), _text(e.lsb)))
        return sc.Slice(lo, w, entry.term)

    def bit_select(self, e):
        """Translate a bit-select `x[i]`.

        A constant index becomes a one-bit slice, with the obligation (`partSelectOk`) that it
        lies within the declared range. An index known only at run time becomes a dynamic read,
        with the obligations that the range of `x` is descending (`rangeDesc`) and that the
        index always selects an existing bit (`inRange`). See
        [Obligations](../translation.md#obligations).
        """
        entry = self._base(e.base, e.loc)
        rng = entry.rng
        if self.mod.is_static(e.index):
            idx = self.mod.static_bv32(e.index, 'the index', 'idx_' + e.base)
            self.mod.obligation('partSelectOk {} {} {} {}'.format(
                _arg(rng.msb), _arg(rng.lsb), _arg(idx), _arg(idx)), e.loc,
                'the bit-select {}[...] lies in the declared range'.format(e.base))
            return sc.Slice(self.mod.slice_lo(rng.lsb, idx), sc.WNum(1), entry.term)
        if not rng.lsb_zero:
            raise unsupported(e.loc, 'dynamic select of {}, whose range does not end at 0'.format(
                e.base))
        self.mod.obligation('rangeDesc {} {}'.format(_arg(rng.msb), _arg(rng.lsb)), e.loc,
                            'the range of {} descends'.format(e.base))
        t_i, svt_i = self.value(e.index)
        self.definedness(e, entry, svt_i)
        return sc.BitRead(svt_i.signed, entry.term, t_i)

    def definedness(self, e, entry, svt_i):
        """Record the obligation that the index of the dynamic read `e` selects a bit, in every
        iteration of the loops around it.

        `entry` is the `_Entry` of the name that `e` reads, and `svt_i` the type of the index.
        The index may read only loop variables and parameters.
        """
        if not isinstance(svt_i.w, sc.WNum):
            raise unsupported(e.loc, 'index of a symbolic width')
        loops = self.loops
        names = {lp.var: lp for lp in loops}

        def env(name, loc):
            if name in names:
                return _Entry(sc.Lit('BitVec.ofNat 32 {}'.format(names[name].nat), sc.WNum(32)),
                              _SVT(sc.WNum(32), True))
            return self.mod.static_env(name, loc)
        idx = _ExprLowering(self.mod, env, static=True)
        try:
            t, svt = idx.value(e.index)
        except TranslationError as err:
            raise unsupported(e.loc, 'dynamic read {}[...] whose index is not a function of '
                              'loop variables and parameters ({}): its definedness obligation '
                              'is not implemented'.format(e.base, err.message))
        width = entry.term.ty.w
        prop = 'inRange {} {} {} {}'.format(
            sc.atom(width), svt.w.n, 'true' if svt.signed else 'false',
            _arg(self.mod.closed_term(t)))
        for lp in reversed(loops):
            prop = '∀ {} : Nat, {} < {} → {}'.format(lp.nat, lp.nat, lp.count, prop)
        self.mod.obligation(prop, e.loc, 'the read {}[...] selects a bit'.format(e.base))


def _wmax(a, b):
    """Return the width of an expression with the two operand widths `a` and `b`.

    An unbased unsized literal (`_FILL`) takes the width of its context and adds none of its
    own.
    """
    if a == _FILL:
        return b
    if b == _FILL:
        return a
    return sc.wmax(a, b)


def _literal32(text):
    """Return the value of `text` if it is a literal Lean term `v#32`, else None.

    The value is read as a signed 32-bit number, as SystemVerilog reads a range bound.
    """
    if text.endswith('#32') and text[:-3].isdigit():
        v = int(text[:-3])
        return v - 2 ** 32 if v >= 2 ** 31 else v
    return None


def _arg(text):
    """Return the Lean term `text` in parentheses if it needs them to be a function argument."""
    return text if ' ' not in text or (text.startswith('(') and text.endswith(')')) else \
        '(' + text + ')'


def _extend(t, w_from, w_to, signed):
    """Return the term `t`, of width `w_from`, extended to the wider width `w_to`.

    The extension is a sign extension if `signed` is true and a zero extension otherwise.
    """
    if w_from == w_to:
        return t
    return sc.Resize(w_to, t, signed, widening=True)


def _truncate(t, w):
    """Return the term `t` truncated to `w` bits.

    If `t` is an extension or a constant of all zeros or all ones, the truncation is folded
    into it, so that extending to a context and then truncating becomes a single resize.
    """
    if sc.width(t) == w:
        return t
    if isinstance(t, sc.Resize) and t.widening:
        return _truncate(t.x, w) if sc.width(t.x) == w else sc.Resize(w, t.x, t.signed)
    if isinstance(t, sc.Const) and t.v in (0, 'ones'):
        return sc.Const(w, t.v)
    return sc.Resize(w, t)


# Statements ---------------------------------------------------------------------------------

@dataclasses.dataclass
class _Loop:
    """A loop around the expression being translated.

    The obligations of the dynamic reads inside the loop quantify over its iterations. `var`
    is the SystemVerilog name of the loop variable, `nat` the Lean name of the iteration index,
    a `Nat`, in those obligations, and `count` the Lean term of the number of iterations.
    """
    var: str
    nat: str
    count: str


class _Builder:
    """A chain of `let` bindings under construction."""

    def __init__(self, names):
        """Start an empty chain whose bindings take fresh names from `names`, a `_Names`."""
        self.names, self.lets = names, []

    def bind(self, base, term):
        """Bind `term` to a new name derived from `base` and return a variable for it.

        If `term` is already a variable, it is returned as is.
        """
        if isinstance(term, sc.Var):
            return term
        name = self.names.fresh(base)
        self.lets.append((name, term))
        return sc.Var(name, term.ty)

    def wrap(self, result):
        """Wrap `result` in all the bindings made so far, in the order they were made."""
        for name, term in reversed(self.lets):
            result = sc.Let(term, name, result)
        return result


# The current value of a procedural variable that has not been assigned yet.
_UNSET = object()


class _Scope:
    """The variables declared in one block of procedural code.

    `vars` maps the name of each variable to its slot, a list `[signal, value]` that holds its
    `_Signal` and its current term, or `_UNSET` before the code assigns it.
    """

    def __init__(self, parent=None):
        """Create an empty scope inside the scope `parent`, or a top scope if it is None."""
        self.parent, self.vars = parent, {}

    def find(self, name):
        """Look up a variable in this scope and then in the enclosing ones.

        Return the variable's slot, or None if no scope declares it.
        """
        s = self
        while s is not None:
            if name in s.vars:
                return s.vars[name]
            s = s.parent
        return None


class _ModuleLowering:
    """Translate one module into a Lean module, in the namespace `Gen.<module>`.

    Parameters stay symbolic. The public parameters of the module become the fields of a
    `Params` structure, of their declared SystemVerilog types (`int unsigned` is `BitVec 32`).
    Every width, bound, loop count and static value is a Lean definition over them, computed
    with the operations of SVCore, including those that SystemVerilog applies implicitly
    (`Op.rangeWidth`, `Op.forDownCount`, ...). Nothing is evaluated at a default value.
    """

    def __init__(self, translator, pmod):
        """Prepare the translation of the module whose AST is `pmod`.

        `translator` is the [`Translator`][sv2lean.lower.Translator] that translates the
        modules that this one instantiates.
        """
        self.tr, self.t = translator, pmod
        self.name = pmod.name
        self.ns = 'Gen.' + _lean_ident(pmod.name)
        self.names = _Names(_RESERVED)
        self.defs = []             # (Lean name or None, text, loc) in order
        self.sourcemap = {}
        self.wf = []               # (Prop text, loc, description)
        self.static_cache = {}     # program text -> def name
        self.width_cache = {}      # (msb, lsb) -> width def name
        self.params, self.locals, self.signals = {}, {}, {}
        self.props, self.untranslated = [], []
        self.choices = []          # (field, binder, width, description)
        self.deps = []
        self.accessors = set()
        self.prop_fields = []      # (field, Lean type, binder, description) of `Props`
        self.defs_tail = []
        for it in pmod.items:
            if isinstance(it, ir.Instance):
                self.names.used.add(_lean_ident(it.name))

    # Definitions ---------------------------------------------------------------------------

    def prop_field(self, base, ty, v, doc):
        """Add a field to the module's `Props` structure and return its name.

        The field holds the bound variable `v`, of Lean type `ty`, which is the value of a
        property of the module or the properties of an instance. Its name is derived from
        `base` and documented with `doc`. Labels and instance names share one SystemVerilog
        scope, but a generated label may still clash with an instance name, so a suffix makes
        the name unique.
        """
        used = {f for f, _, _, _ in self.prop_fields}
        name, n = base, 0
        while name in used:
            n += 1
            name = '{}_{}'.format(base, n)
        self.prop_fields.append((name, ty, v, doc))
        return name

    def define_prop(self, name, text_fn, doc, tail=False):
        """Add the Lean definition of a property accessor, such as `prop.<path>.<label>`, and
        return its name.

        Accessor names are dotted, so they are kept apart from the names of the other
        definitions and bindings. `text_fn` is called with the final name to produce the
        definition, and `doc` becomes its doc comment. With `tail`, the definition is placed
        after the program of the module, which it reads.
        """
        base, n = name, 0
        while name in self.accessors:
            n += 1
            name = '{}_{}'.format(base, n)
        self.accessors.add(name)
        text = '/-- {} -/\n{}'.format(doc, text_fn(name))
        if tail:
            self.defs_tail.append(text)
        else:
            self.defs.append((name, text, None))
        return name

    def define(self, base, text_fn, loc, doc):
        """Add a Lean definition to the module and return its name.

        The name is derived from `base`. `text_fn` is called with the final name to produce
        the definition, `doc` becomes its doc comment, and `loc` is recorded in the source
        map.
        """
        name = self.names.fresh(base)
        self.defs.append((name, '/-- {} -/\n{}'.format(doc, text_fn(name)), loc))
        self.sourcemap[name] = str(loc) if loc else None
        return name

    def closed_term(self, term):
        """Return the Lean term for the value of `term`, a term that reads no variables."""
        if isinstance(term, sc.Lit):
            return term.text
        if isinstance(term, sc.Const) and isinstance(term.w, sc.WNum) and term.v != 'ones':
            return '{}#{}'.format(term.v, term.w.n)
        return sc.program(term)

    def static_def(self, term, base, loc, doc):
        """Return a Lean term for `term`, a value that depends on the parameters only.

        A literal is returned as is. Any other value is lifted into a Lean definition over the
        parameters `p`, named from `base`, documented with `doc` and located at `loc` in the
        source map. Values with the same text share one definition.
        """
        if isinstance(term, sc.Lit):
            return term.text
        if isinstance(term, sc.Const) and isinstance(term.w, sc.WNum) and term.v != 'ones':
            return '{}#{}'.format(term.v, term.w.n)
        key = sc.program(term)
        if key not in self.static_cache:
            vt = term.ty.lean()
            self.static_cache[key] = self.define(
                base, lambda n: 'def {} (p : Params) : {} :=\n  {}'.format(
                    n, vt, self.closed_term(term)), loc, doc)
        return '{} p'.format(self.static_cache[key])

    def obligation(self, prop, loc, why):
        """Record a condition that the parameters must satisfy for the translation to be
        faithful.

        The condition (`prop`, as Lean text) becomes part of the module's `wf` predicate, which
        every proposition about the module requires of the parameters. `loc` is the source
        location that the condition comes from, and `why` explains it to the reader. Duplicates
        are ignored.
        """
        if all(p != prop for p, _, _ in self.wf):
            self.wf.append((prop, loc, why))

    def static_env(self, name, loc):
        """Look up a name in an expression that must be static, such as a width.

        Only parameters and local parameters are allowed, and reading a signal is an error.
        """
        if name in self.locals:
            return self.locals[name]
        if name in self.params:
            return self.params[name]
        if name in self.signals:
            raise unsupported(loc, '{} is a signal, read where a static value is required'.format(
                name))
        raise invalid(loc, 'unknown name {}'.format(name))

    def is_static(self, e):
        """Return whether `e` only reads parameters and local parameters."""
        try:
            _ExprLowering(self, self.static_env, static=True).selftype(e)
            self._check_static(e)
            return True
        except TranslationError:
            return False

    def _check_static(self, e):
        """Raise a `TranslationError` if the expression `e` reads a name that is not a
        parameter."""
        if isinstance(e, ir.Ident):
            self.static_env(e.name, e.loc)
        for f in dataclasses.fields(e) if dataclasses.is_dataclass(e) else []:
            v = getattr(e, f.name)
            for x in (v if isinstance(v, tuple) else [v]):
                if dataclasses.is_dataclass(x) and not isinstance(x, ir.TypeSpec) and \
                        type(x).__module__ == ir.__name__:
                    self._check_static(x)

    def static(self, e):
        """Return the term and the type (an `_SVT`) of `e`, which must be static."""
        return _ExprLowering(self, self.static_env, static=True).value(e)

    def static_bv32(self, e, what, base='v'):
        """Return a Lean term of type `BitVec 32` for the static expression `e`, which
        SystemVerilog reads as a 32-bit bound or index.

        `what` names the role of `e` in messages and documentation, and `base` is the base of
        the name of the definition, if one is needed.
        """
        t, svt = self.static(e)
        if svt.w != sc.WNum(32):
            raise unsupported(getattr(e, 'loc', None), '{} that is not a 32-bit expression'.format(
                what))
        return self.static_def(t, base, getattr(e, 'loc', None), '{} `{}` ({})'.format(
            what, _text(e), getattr(e, 'loc', '')))

    def static_count(self, e, loc):
        """Return a Lean `Nat` term for the static count `e` of a replication.

        This also records the obligation that the count is positive.
        """
        t, svt = self.static(e)
        v = self.static_def(t, 'v', loc, 'replication count `{}`'.format(_text(e)))
        nat = '({}).{}'.format(v, 'toInt.toNat' if svt.signed else 'toNat')
        self.obligation('0 < {}'.format(nat), loc, 'a replication count is positive')
        return nat

    def slice_lo(self, dlsb, lsb):
        """Return the Lean term of the offset of a part-select, `Op.sliceLo dlsb lsb`.

        `dlsb` is the least significant bound of the declared range and `lsb` that of the
        select. For literal bounds the offset is computed here, reading the bounds as signed
        32-bit values as `Op.sliceLo` does.
        """
        a, b = _literal32(dlsb), _literal32(lsb)
        if a is not None and b is not None:
            return str(max(b - a, 0))
        return 'Op.sliceLo {} {}'.format(_arg(dlsb), _arg(lsb))

    def width_def(self, msb, lsb, base, sv):
        """Return the width of the range `[msb:lsb]`.

        The width is `Op.rangeWidth msb lsb`, with the bounds read as signed 32-bit values.
        For numeric bounds the width is computed directly. Otherwise a Lean definition of the
        width is added (once for each pair of bounds), named from `base` and documented with
        `sv`, the range as written in the source.
        """
        lm, ll = _literal32(msb), _literal32(lsb)
        if lm is not None and ll is not None:
            return sc.WNum(abs(lm - ll) + 1)     # Op.rangeWidth of two literal bounds
        key = (msb, lsb)
        if key not in self.width_cache:
            self.width_cache[key] = self.define(
                'W_' + base, lambda n: ('@[irreducible] def {} (p : Params) : Nat :=\n'
                                        '  Op.rangeWidth {} {}').format(n, _arg(msb), _arg(lsb)),
                None, 'The width of `{}`.'.format(sv))
        return sc.WRef('{} p'.format(self.width_cache[key]))

    # Types ---------------------------------------------------------------------------------

    def svtype(self, ts, what, base='x'):
        """Return the type of a declaration, as an `_SVT`, and its declared range.

        `ts` is the declared data type, an `ir.TypeSpec`, such as `logic [W-1:0]`. The range is
        a `_Range`, or None for a type without one. `what` describes the declaration in
        messages, and `base` is the base of the names of the definitions of the bounds and the
        width.
        """
        if ts is None:
            raise unsupported(None, 'implicitly typed ' + what)
        if ts.keyword in _INT_TYPES:
            if ts.dims:
                raise invalid(ts.loc, 'packed dimensions on ' + ts.keyword)
            signed = True if ts.signed is None else ts.signed
            return _SVT(sc.WNum(_INT_TYPES[ts.keyword]), signed), None
        if ts.keyword in _BIT_TYPES:
            signed = bool(ts.signed)
            if not ts.dims:
                return _SVT(sc.WNum(1), signed), None
            (m, l), = ts.dims
            msb = self.static_bv32(m, 'the bound', 'msb_' + base)
            lsb = self.static_bv32(l, 'the bound', 'lsb_' + base)
            w = self.width_def(msb, lsb, base, '[{}:{}]'.format(_text(m), _text(l)))
            return _SVT(w, signed), _Range(msb, lsb, lsb == '0#32')
        raise unsupported(ts.loc, '{} of type {}'.format(what, ts.text))

    def width_ref(self, svt):
        """Describe the width of the type `svt` so that a parent module can refer to it.

        See `export_width` for the description.
        """
        return self.export_width(svt.w)

    def export_width(self, w):
        """Describe the width `w` so that a parent module can refer to it.

        Returns `('num', n)` for a known number, or `('fn', f)` where `f` builds the Lean term
        of the width from a term for this module's parameters.
        """
        if isinstance(w, sc.WNum):
            return ('num', w.n)
        exported = getattr(w, 'exported', None)
        if exported is not None:
            return ('fn', exported)
        name = w.text.split()[0]
        if not w.text.endswith(' p') or ' ' in w.text[:-2]:
            raise unsupported(None, 'width {} that a parent module cannot name'.format(w.text))
        ns = self.ns
        return ('fn', lambda pt, name=name, ns=ns: '{}.{} {}'.format(ns, name, pt))

    # The module ----------------------------------------------------------------------------

    def lower(self):
        """Translate the module and return the result as a [`ModuleOut`][sv2lean.lower.ModuleOut].

        The translation runs in these steps:

        1. **Parameters.** The public parameters become the fields of `Params`, and the local
           parameters become definitions over `Params`.
        2. **Signals.** Ports and variables are declared with their types: a width, which is a
           symbolic term given a named definition, and a signedness.
        3. **Static properties.** The properties of `initial` blocks read only parameters, and
           become predicates over `Params`.
        4. **Drivers.** Continuous assignments, `always_comb` blocks and instances are ordered
           by the signals they read and write, so that each signal is driven before it is
           read.
        5. **Program.** The drivers, in that order, are translated into one chain of `let`
           bindings. For a combinational module, its result is the `Result` of the module,
           which holds its `Outputs` and its `Props`. A module with an `always_ff` block
           becomes a sequential program instead, with a next-state function and an output
           function.

        The module's definitions, its well-formedness predicate `wf`, its structures and its
        program are then put together as the text of a Lean module.
        """
        t = self.t
        self._params()
        self._signals()
        items = [it for it in t.items if not isinstance(it, (ir.VarDecl, ir.Param))]
        ffs = [it for it in items if isinstance(it, ir.AlwaysFF)]
        for it in items:
            if isinstance(it, ir.Initial):
                for prop in it.props:
                    self._static_prop(prop)
            elif isinstance(it, ir.ConcurrentProp):
                self.untranslated.append(it)
        drivers = [it for it in items if isinstance(it, (ir.ContAssign, ir.AlwaysComb,
                                                         ir.Instance))]
        if ffs:
            return self._sequential(ffs, drivers)
        return self._combinational(drivers)

    def _params(self):
        """Declare the public parameters as fields of `Params`, and define the local
        parameters over them."""
        public = [p for p in self.t.params if not p.local]
        fields = []
        for prm in public:
            svt, rng = self.svtype(prm.type, 'parameter {}'.format(prm.name))
            if rng is not None:
                raise unsupported(prm.loc, 'parameter {} of a ranged type (only int-like and '
                                  '1-bit types)'.format(prm.name))
            field = _lean_ident(prm.name)
            self.params[prm.name] = _Entry(sc.Lit('p.{}'.format(field), svt.w), svt)
            fields.append((prm, field, svt))
        self.param_fields = fields
        locals_ = [p for p in self.t.params if p.local] + \
            [it for it in self.t.items if isinstance(it, ir.Param)]
        for prm in locals_:
            if prm.default is None:
                raise invalid(prm.loc, 'localparam {} without a value'.format(prm.name))
            el = _ExprLowering(self, self.static_env, static=True)
            if prm.type is None:
                term, svt = el.value(prm.default)
                if svt.w == _FILL:
                    raise invalid(prm.loc, 'untyped localparam {} = {}'.format(
                        prm.name, _text(prm.default)))
            else:
                svt, _ = self.svtype(prm.type, 'localparam {}'.format(prm.name), prm.name)
                term = el.convert(prm.default, svt)
            vt = sc.TBv(svt.w).lean()
            name = self.define(
                _lean_ident(prm.name), lambda n: 'def {} (p : Params) : {} :=\n  {}'.format(
                    n, vt, self.closed_term(term)), prm.loc, '`{}` ({})'.format(prm.text, prm.loc))
            self.locals[prm.name] = _Entry(sc.Lit('{} p'.format(name), svt.w), svt)

    def _signals(self):
        """Declare the ports and variables of the module."""
        for port in self.t.ports:
            self._signal(port.name, port.direction, port.type, port.loc)
        for it in self.t.items:
            if isinstance(it, ir.VarDecl):
                self._signal(it.name, 'var', it.type, it.loc)

    def _signal(self, name, kind, ts, loc):
        """Declare a signal of the given kind and type and return its `_Signal`."""
        if name in self.signals or name in self.params or name in self.locals:
            raise invalid(loc, '{} is declared twice'.format(name))
        svt, rng = self.svtype(ts, 'signal {}'.format(name), name)
        self.signals[name] = _Signal(name, kind, svt, rng, self.width_ref(svt), loc)
        return self.signals[name]

    def _static_prop(self, prop):
        """Translate a property of an `initial` block into a predicate over the parameters."""
        el = _ExprLowering(self, self.static_env, static=True)
        try:
            term = el.cond(prop.expr)
        except TranslationError as e:
            raise unsupported(prop.loc, 'property {} in an initial block that is not '
                              'parameter-only: {}'.format(prop.label, e.message))
        if prop.flavor == 'cover':
            raise unsupported(prop.loc, 'cover in an initial block')
        name = self.define_prop(
            'prop.' + _lean_ident(prop.label),
            lambda n: 'def {} (p : Params) : BitVec 1 :=\n  {}'.format(n, self.closed_term(term)),
            '`{}: {} ({})` ({}), parameter-only: 1 if it holds'.format(
                prop.label, prop.flavor, _text(prop.expr), prop.loc))
        self.props.append(PropInfo((), prop.label, prop.flavor, True, name, str(prop.loc),
                                   _text(prop.expr), prop.labeled))

    # Drivers -------------------------------------------------------------------------------

    def _deps(self, d):
        """Return the sets of module signals that the driver `d` reads and writes."""
        if isinstance(d, ir.ContAssign):
            if not isinstance(d.lhs, ir.Ident):
                raise unsupported(d.loc, 'continuous assignment to a select')
            return self._reads(d.rhs, set()), {d.lhs.name}
        if isinstance(d, ir.Instance):
            child = self.tr.module(d.module, d.loc)
            ins = {x[0] for x in child.inputs}
            reads = set()
            for port, e in d.conns:
                if e is not None and port in ins:
                    reads |= self._reads(e, set())
            return reads, self._instance_writes(d)
        if isinstance(d, ir.AlwaysComb):
            writes = set()
            self._writes(d.body, set(), writes)
            reads = self._reads(d.body, set()) - writes
            return reads, writes
        raise TypeError(d)

    def _reads(self, node, local):
        """Return the set of module signals that `node`, a statement or an expression, reads.

        The names in `local` are local variables, which hide the module signals of the same
        name.
        """
        out = set()
        if isinstance(node, ir.Block):
            local = local | {v.name for v in node.decls}
        if isinstance(node, ir.ForDown):
            out |= self._reads(node.start, local)
            local = local | {node.var}
            out |= self._reads(node.body, local)
            return out
        if isinstance(node, (ir.Ident,)):
            if node.name not in local and node.name in self.signals:
                out.add(node.name)
            return out
        if isinstance(node, (ir.BitSel, ir.PartSel)) and node.base not in local and \
                node.base in self.signals:
            out.add(node.base)
        if isinstance(node, ir.Assign):
            target = node.lhs
            if isinstance(target, ir.BitSel):
                out |= self._reads(target.index, local)
            return out | self._reads(node.rhs, local)
        if dataclasses.is_dataclass(node) and not isinstance(node, ir.TypeSpec):
            for f in dataclasses.fields(node):
                v = getattr(node, f.name)
                for x in (v if isinstance(v, tuple) else [v]):
                    if dataclasses.is_dataclass(x) and type(x).__module__ == ir.__name__ and \
                            not isinstance(x, ir.TypeSpec):
                        out |= self._reads(x, local)
        return out

    def _writes(self, node, local, out):
        """Add to `out` the signals that the statement `node` assigns, except the local
        variables in `local`."""
        if isinstance(node, ir.Block):
            local = local | {v.name for v in node.decls}
            for s in node.stmts:
                self._writes(s, local, out)
        elif isinstance(node, ir.Assign):
            name = node.lhs.name if isinstance(node.lhs, ir.Ident) else node.lhs.base
            if name not in local:
                out.add(name)
        elif isinstance(node, ir.If):
            self._writes(node.then, local, out)
            if node.els is not None:
                self._writes(node.els, local, out)
        elif isinstance(node, ir.ForDown):
            self._writes(node.body, local | {node.var}, out)

    def _order(self, drivers):
        """Return the drivers in an order where each signal is driven before it is read.

        Two drivers of one signal, a read of an undriven signal, an undriven output and a
        combinational loop are errors.
        """
        info = []
        driver_of = {}
        for d in drivers:
            reads, writes = self._deps(d)
            for w in writes:
                if w not in self.signals:
                    raise invalid(d.loc, 'assignment to {}, which is not a declared signal'.format(
                        w))
                if self.signals[w].kind == 'input':
                    raise invalid(d.loc, 'assignment to the input {}'.format(w))
                if w in driver_of:
                    raise invalid(d.loc, '{} has two drivers (also at {})'.format(
                        w, driver_of[w].loc))
                driver_of[w] = d
            info.append((d, reads, writes))
        order = []
        available = {n for n, s in self.signals.items() if s.kind == 'input'}
        available |= set(self.registers_raw)
        pending = list(info)
        while pending:
            for k, (d, reads, writes) in enumerate(pending):
                missing = {r for r in reads if r not in available}
                undriven = {r for r in missing if r not in driver_of}
                if undriven:
                    raise unsupported(d.loc, 'read of the undriven signal(s) {}'.format(
                        ', '.join(sorted(undriven))))
                if not missing:
                    order.append(d)
                    available |= writes
                    del pending[k]
                    break
            else:
                raise invalid(pending[0][0].loc, 'combinational loop through {}'.format(
                    ', '.join(sorted({w for _, _, ws in pending for w in ws}))))
        for name, s in self.signals.items():
            if s.kind == 'output' and name not in available:
                raise unsupported(s.loc, 'output {} has no driver'.format(name))
        return order

    def _instance_writes(self, d):
        """Return the set of signals that the outputs of the instance `d` drive."""
        child = self.tr.module(d.module, d.loc)
        outs = {o[0] for o in child.outputs}
        writes = set()
        for port, e in d.conns:
            if port in outs and e is not None:
                if not isinstance(e, ir.Ident) or e.name not in self.signals:
                    raise unsupported(e.loc if hasattr(e, 'loc') else d.loc,
                                      'output connection to an expression other than a signal')
                writes.add(e.name)
        return writes

    registers_raw = ()

    # Programs ------------------------------------------------------------------------------

    def module_env(self, values):
        """Return the name lookup for driver code, which gives each signal its current value.

        `values` maps each signal that has been driven so far to its current term.
        """
        def env(name, loc):
            if name in self.signals:
                s = self.signals[name]
                if name not in values:
                    raise invalid(loc, '{} is read before it is driven'.format(name))
                return _Entry(values[name], s.svt, s.range, s)
            return self.static_env(name, loc)
        return env

    def _combinational(self, drivers):
        """Translate a module without registers into its `run` program and return the
        `ModuleOut`."""
        prog_names = self.names
        inputs = [s for s in self.signals.values() if s.kind == 'input']
        values = {}
        in_vars = []
        for s in inputs:
            v = sc.Var(prog_names.fresh(_lean_ident(s.name)), sc.TBv(s.svt.w))
            values[s.name] = v
            in_vars.append((s, v))
        b = _Builder(prog_names)
        runtime_props = []
        for d in self._order(drivers):
            self._driver(d, b, values, runtime_props, prog_names)
        outputs = [s for s in self.signals.values() if s.kind == 'output']
        result = sc.Mk([sc.Mk([values[s.name] for s in outputs], sc.TNamed('Outputs p')),
                        sc.Mk([v for _, _, v, _ in self.prop_fields], sc.TNamed('Props p'))],
                       sc.TNamed('Result p'))
        body = sc.dce(b.wrap(result))
        return self._emit_comb(in_vars, outputs, runtime_props, body)

    def _driver(self, d, b, values, runtime_props, names):
        """Translate the driver `d`, adding its bindings to the `_Builder` `b`.

        The new values of the signals it drives are stored in `values`, and its properties
        are appended to `runtime_props`.
        """
        if isinstance(d, ir.ContAssign):
            s = self.signals[d.lhs.name]
            el = _ExprLowering(self, self.module_env(values))
            values[s.name] = b.bind(_lean_ident(s.name), el.convert(d.rhs, s.svt))
        elif isinstance(d, ir.AlwaysComb):
            _ProceduralLowering(self, b, values, runtime_props, names).block(d)
        elif isinstance(d, ir.Instance):
            self._instance(d, b, values, runtime_props, names)

    def _instance(self, d, b, values, runtime_props, names):
        """Translate the instance `d` into a call of the `run` program of its module.

        The instantiated module is translated first. Its parameters become a definition
        `<instance>.params`, computed from those of this module. Its inputs are converted to
        the types of its ports, its choices are added to the choices of this module, named by
        instance path, and its outputs are read from the result of the call. Its properties
        become properties of this module, under the instance name, and its `wf` becomes an
        obligation of this module.
        """
        child = self.tr.module(d.module, d.loc)
        if child.sequential:
            raise unsupported(d.loc, 'instance of the sequential module {}'.format(d.module))
        if d.module not in self.deps:
            self.deps.append(d.module)
        inst = _lean_ident(d.name)
        self._param_map(d, child)  # defines `<instance>.params`
        conns = dict(d.conns)
        known = {x[0] for x in child.inputs} | {x[0] for x in child.outputs}
        for port in conns:
            if port not in known:
                raise invalid(d.loc, '{} has no port {}'.format(d.module, port))

        ns = self.ns

        def cw(ref):
            if ref[0] == 'num':
                return sc.WNum(ref[1])
            return _wterm(ref, '({}.params p)'.format(inst), lambda pt, ref=ref: ref[1](
                '({}.{}.params {})'.format(ns, inst, pt)))
        el = _ExprLowering(self, self.module_env(values))
        args = []
        for port, field, ref in child.inputs:
            e = conns.get(port)
            if e is None:
                raise unsupported(d.loc, 'input {} of {} is not connected'.format(port, d.name))
            psvt = _child_port_svt(child, port, cw(ref))
            args.append(b.bind('{}_{}'.format(d.name, port), el.convert(e, psvt)))
        chs = []
        for field, ref, desc in child.choices:
            w = cw(ref)
            v = sc.Var(names.fresh('{}__{}'.format(d.name, field)), sc.TBv(w))
            self.choices.append(('{}__{}'.format(d.name, field), v.name, w,
                                 '{}, in `{}`'.format(desc, d.name)))
            chs.append(v)
        prop_rt = [p for p in child.props if not p.static]
        cparams = '({}.params p)'.format(inst)
        rtype = sc.TNamed('{}.Result {}'.format(child.ns, cparams))
        ptype = sc.TNamed('{}.Props {}'.format(child.ns, cparams))
        otype = sc.TNamed('{}.Outputs {}'.format(child.ns, cparams))
        call = sc.Call('{}.run'.format(child.ns),
                       '{}.params p'.format(inst), args, chs, rtype)
        r = b.bind('{}_out'.format(d.name), call)
        for port, field, ref in child.outputs:
            e = conns.get(port)
            if e is None:
                continue
            s = self.signals[e.name]
            psvt = _child_port_svt(child, port, cw(ref))
            val = sc.Field(sc.Field(r, 'out', otype), field, sc.TBv(cw(ref)))
            values[s.name] = b.bind(_lean_ident(s.name), _convert_term(val, psvt, s.svt))
        if prop_rt:
            v = b.bind('{}_prop'.format(d.name), sc.Field(r, 'prop', ptype))
            fname = self.prop_field(inst, ptype.text, v, 'The properties of the instance '
                                    '`{}` of `{}` ({})'.format(d.name, d.module, d.loc))
            for prop in prop_rt:
                runtime_props.append((PropInfo((d.name,) + prop.path, prop.label, prop.flavor,
                                               False, None, prop.loc, prop.text, prop.labeled,
                                               (fname,) + prop.field), None))
        for prop in child.props:
            if prop.static:
                acc = self.define_prop('prop.{}.{}'.format(inst, prop.accessor[len('prop.'):]),
                                       lambda nm: ('def {} (p : Params) : BitVec 1 :=\n'
                                                   '  {}.{} ({}.params p)').format(
                                           nm, child.ns, prop.accessor, inst),
                                       '`{}` of the instance `{}`, parameter-only'.format(
                                           prop.label, d.name))
                self.props.append(PropInfo((d.name,) + prop.path, prop.label, prop.flavor, True,
                                           acc, prop.loc, prop.text, prop.labeled))
        self.obligation('{}.wf ({}.params p)'.format(child.ns, inst), d.loc,
                        'the instance {} is well formed'.format(d.name))

    def _param_map(self, d, child):
        """Define the parameters of the instance `d` of the module `child` and return the name.

        Each parameter takes the value that the instance overrides it with, or else its
        default.
        """
        overrides = dict(d.params)
        for name in overrides:
            if name not in {x[0] for x in child.params}:
                raise invalid(d.loc, '{} has no parameter {}'.format(d.module, name))
        fields = []
        el = _ExprLowering(self, self.static_env, static=True)
        for sv_name, field, type_text, lean_type, svt in child.param_svts:
            if sv_name in overrides:
                term = el.convert(overrides[sv_name], svt)
                fields.append('{} := {}'.format(field, self.closed_term(term)))
            else:
                default = child.param_defaults.get(sv_name)
                if default is None:
                    raise unsupported(d.loc, 'parameter {} of {} has no value'.format(
                        sv_name, d.name))
                fields.append('{} := {}'.format(field, default))
        inst = _lean_ident(d.name)
        return self.define('{}.params'.format(inst), lambda n: (
            'def {} (p : Params) : {}.Params :=\n  {{ {} }}').format(
            n, child.ns, ', '.join(fields)), d.loc,
            'The parameters of the instance `{}` of `{}` ({})'.format(d.name, d.module, d.loc))

    # Sequential modules (standalone translation only) --------------------------------------

    def _sequential(self, ffs, drivers):
        """Translate a module with an `always_ff` block into its `next` and `output` programs
        and return the `ModuleOut`.

        Such a module is translated for standalone use only, as it cannot be instantiated.
        `next` computes the next state from the register values before the clock edge.
        `output` computes the outputs from the registers as an asynchronous reset holds them:
        while the reset is asserted, a register reads as its reset value.
        """
        if len(ffs) != 1:
            raise unsupported(ffs[1].loc, 'more than one always_ff block')
        ff = ffs[0]
        if any(isinstance(d, (ir.Instance, ir.AlwaysComb)) for d in drivers):
            raise unsupported(ff.loc, 'a sequential module with instances or always_comb blocks')
        regs = set()
        self._writes(ff.body, set(), regs)
        for r in regs:
            if r not in self.signals or self.signals[r].kind == 'input':
                raise invalid(ff.loc, 'always_ff assigns {}'.format(r))
        reg_list = [s for s in self.signals.values() if s.name in regs]
        if ff.clock not in self.signals or self.signals[ff.clock].kind != 'input' or \
                self.signals[ff.clock].svt.w != sc.WNum(1):
            raise unsupported(ff.loc, 'clock {} is not a 1-bit input'.format(ff.clock))
        self.registers_raw = tuple(regs)
        names = self.names
        state_vars, in_vars, values = [], [], {}
        for s in reg_list:
            v = sc.Var(names.fresh(_lean_ident(s.name)), sc.TBv(s.svt.w))
            state_vars.append((s, v))
        for s in self.signals.values():
            if s.kind == 'input' and s.name != ff.clock:
                v = sc.Var(names.fresh(_lean_ident(s.name)), sc.TBv(s.svt.w))
                in_vars.append((s, v))
        raw = {s.name: v for s, v in state_vars}
        raw.update({s.name: v for s, v in in_vars})
        # Clock reads outside the event control are not translated.
        for d in drivers:
            if ff.clock in self._deps(d)[0]:
                raise unsupported(d.loc, 'the clock {} is read'.format(ff.clock))
        reset_values, rest = self._reset_branch(ff, raw)
        # Next state: nonblocking assignments, from the values before the edge.
        b = _Builder(names)
        nxt = _NextStateLowering(self, b, raw).stmt(ff.body, dict(raw))
        next_body = sc.dce(b.wrap(sc.tuple_term([nxt[s.name] for s, _ in state_vars])))
        # Outputs: the registers as the reset holds them, then the drivers.
        b2 = _Builder(names)
        values = dict(raw)
        if reset_values:
            rst, edge = ff.reset
            asserted = sc.Op1('not', raw[rst]) if edge == 'negedge' else raw[rst]
            for s, v in state_vars:
                if s.name in reset_values:
                    values[s.name] = b2.bind(_lean_ident(s.name), sc.Mux(
                        asserted, reset_values[s.name], v))
        runtime_props = []
        for d in self._order(drivers):
            self._driver(d, b2, values, runtime_props, names)
        outputs = [s for s in self.signals.values() if s.kind == 'output']
        out_body = sc.dce(b2.wrap(sc.tuple_term([values[s.name] for s in outputs] +
                                                [v for _, v in runtime_props])))
        return self._emit_seq(ff, state_vars, in_vars, outputs, runtime_props, next_body,
                              out_body)

    def _reset_branch(self, ff, raw):
        """Return the reset values of the registers and the rest of the `always_ff` body.

        The body must start with the branch of the asynchronous reset, if there is one, and
        that branch must assign static values to the registers. The reset values are returned
        as a map from each register to its value.
        """
        if ff.reset is None:
            return {}, ff.body
        rst, edge = ff.reset
        body = ff.body
        while isinstance(body, ir.Block) and len(body.stmts) == 1 and not body.decls:
            body = body.stmts[0]
        if not isinstance(body, ir.If):
            raise unsupported(ff.loc, 'always_ff with an asynchronous reset that does not start '
                              'with `if (reset)`')
        c = body.cond
        want_low = edge == 'negedge'
        ok = (isinstance(c, ir.Unary) and c.op in ('!', '~') and isinstance(c.x, ir.Ident) and
              c.x.name == rst and want_low) or \
             (isinstance(c, ir.Ident) and c.name == rst and not want_low)
        if not ok or self.signals.get(rst) is None or self.signals[rst].svt.w != sc.WNum(1):
            raise unsupported(ff.loc, 'reset condition {} for {} {}'.format(
                _text(c), edge, rst))
        values = {}

        def collect(s):
            if isinstance(s, ir.Block):
                if s.decls:
                    raise unsupported(s.loc, 'declarations in the reset branch')
                for x in s.stmts:
                    collect(x)
            elif isinstance(s, ir.Assign) and s.nonblocking and isinstance(s.lhs, ir.Ident):
                sig = self.signals[s.lhs.name]
                el = _ExprLowering(self, self.static_env, static=True)
                try:
                    values[s.lhs.name] = el.convert(s.rhs, sig.svt)
                except TranslationError as e:
                    raise unsupported(s.loc, 'reset value that is not static: ' + e.message)
            else:
                raise unsupported(getattr(s, 'loc', ff.loc), 'statement in the reset branch')
        collect(body.then)
        return values, body.els

    # Emission ------------------------------------------------------------------------------

    def _params_text(self):
        """Return the Lean text of the `Params` structure."""
        lines = ['/-- The public parameters of `{}`, of their declared SV types. -/'.format(
                 self.name), 'structure Params where']
        for prm, field, svt in self.param_fields:
            lines.append('  /-- `{}` ({}) -/'.format(prm.text, prm.loc))
            lines.append('  {} : BitVec {}'.format(field, sc.atom(svt.w)))
        if not self.param_fields:
            lines.append('  mk ::')
        lines.append('  deriving DecidableEq, Repr')
        return '\n'.join(lines)

    def _record(self, kind, entries, doc):
        """Return the Lean text of a structure of bit vectors called `kind`.

        `entries` lists its fields, each as (field, width, description), and `doc` is its doc
        comment.
        """
        return self._structure(kind, [(f, 'BitVec {}'.format(sc.atom(w)), d)
                                      for f, w, d in entries], doc)

    def _structure(self, kind, entries, doc):
        """Return the Lean text of a structure called `kind` over the parameters.

        `entries` lists its fields, each as (field, Lean type, description), and `doc` is its
        doc comment.
        """
        lines = ['/-- {} -/'.format(doc), 'structure {} (p : Params) where'.format(kind)]
        for field, ty, d in entries:
            lines.append('  /-- {} -/'.format(d))
            lines.append('  {} : {}'.format(field, ty))
        return '\n'.join(lines)

    def _wf_text(self):
        """Return the Lean text of `wf`, the conjunction of the module's obligations."""
        if not self.wf:
            body = 'True'
        else:
            body = ' ∧\n  '.join('({})'.format(p) for p, _, _ in self.wf)
        doc = ['Well-formedness and definedness of `{}` for the parameters `p`: the obligations '
               'its translation emits.'.format(self.name)]
        for p, loc, why in self.wf:
            doc.append('- {}{}'.format(why, ' ({})'.format(loc) if loc else ''))
        return '/-- {} -/\ndef wf (p : Params) : Prop :=\n  {}'.format('\n'.join(doc), body)

    def _emit_comb(self, in_vars, outputs, runtime_props, body):
        """Return the `ModuleOut` of a combinational module whose `run` program is `body`."""
        own_choices = [c for c in self.choices]
        blocks = []
        blocks.append(self._record('Inputs', [(_lean_ident(s.name), s.svt.w, '`{} {}` ({})'.format(
            s.kind, s.name, s.loc)) for s, _ in in_vars], 'The inputs of `{}`.'.format(self.name)))
        blocks.append(self._record('Choices', [(f, w, d) for f, _, w, d in own_choices],
                                   'The choices of `{}`: values SV leaves undefined, each free and '
                                   'independent.'.format(self.name)))
        blocks.append(self._record('Outputs', [(_lean_ident(s.name), s.svt.w, '`{} {}` ({})'.format(
            s.kind, s.name, s.loc)) for s in outputs], 'The outputs of `{}`.'.format(self.name)))
        blocks.append(self._structure('Props', [(f, ty, d) for f, ty, _, d in self.prop_fields],
                                      'The properties of `{}` evaluated in a step, and those of '
                                      'its instances.'.format(self.name)))
        blocks.append('/-- The results of `{0}` in a step: its outputs and its properties. -/\n'
                      'structure Result (p : Params) where\n'
                      '  /-- The outputs of `{0}`. -/\n  out : Outputs p\n'
                      '  /-- The properties of `{0}` and of its instances. -/\n'
                      '  prop : Props p'.format(self.name))
        names = {v.name: 'i.{}'.format(_lean_ident(s.name)) for s, v in in_vars}
        names.update({b: 'c.{}'.format(f) for f, b, _, _ in own_choices})
        blocks.append('/-- The program of `{}` ({}). -/\n'
                      'def run (p : Params) (i : Inputs p) (c : Choices p) : '
                      'Result p :=\n{}'.format(
                          self.name, self.t.loc, sc.program(body, names, 2)))
        for prop, _ in runtime_props:
            path = '.'.join(prop.path + (prop.label,))
            name = self.define_prop(
                'prop.' + '.'.join(_lean_ident(x) for x in prop.path + (prop.label,)),
                lambda n, prop=prop: 'def {} (p : Params) (i : Inputs p) (c : Choices p) : '
                'BitVec 1 :=\n  (run p i c).prop.{}'.format(n, '.'.join(prop.field)),
                'The value of `{}: {} ({})` ({}): 1 if it holds.'.format(
                    path, prop.flavor, prop.text, prop.loc), tail=True)
            self.props.append(dataclasses.replace(prop, accessor=name))
        self.inputs_out = [(s.name, _lean_ident(s.name), self.width_ref(s.svt)) for s, _ in in_vars]
        self.outputs_out = [(s.name, _lean_ident(s.name), self.width_ref(s.svt)) for s in outputs]
        return self._finish(blocks, sequential=False, registers=[])

    def _emit_seq(self, ff, state_vars, in_vars, outputs, runtime_props, next_body, out_body):
        """Return the `ModuleOut` of a sequential module whose `next` and `output` programs
        are `next_body` and `out_body`."""
        if runtime_props:
            raise unsupported(ff.loc, 'properties in a sequential module')
        blocks = []
        blocks.append(self._record('Inputs', [(_lean_ident(s.name), s.svt.w, '`{} {}` ({})'.format(
            s.kind, s.name, s.loc)) for s, _ in in_vars],
            'The inputs of `{}`, but its clock `{}`.'.format(self.name, ff.clock)))
        stype = sc.tuple_type([sc.TBv(s.svt.w) for s, _ in state_vars])
        otype = sc.tuple_type([sc.TBv(s.svt.w) for s in outputs])
        blocks.append(('/-- The registers of `{}`: {}. -/\n'
                       'abbrev State (p : Params) : Type :=\n  {}').format(
            self.name, ', '.join('`{}`'.format(s.name) for s, _ in state_vars), stype.lean()))
        blocks.append(('/-- The outputs of `{}`. -/\n'
                       'abbrev Result (p : Params) : Type :=\n  {}').format(
            self.name, otype.lean()))
        sargs = ' '.join('({} : {})'.format(v.name, v.ty.lean()) for _, v in state_vars)
        args = ' '.join('({} : {})'.format(v.name, v.ty.lean()) for _, v in in_vars)
        blocks.append('/-- The next state of `{}` at a rising edge of `{}`, from the registers '
                      'before it ({}). -/\n'
                      'def next (p : Params) {} {} :\n    State p :=\n{}'.format(
                          self.name, ff.clock, ff.loc, sargs, args,
                          sc.program(next_body, indent=2)))
        blocks.append(('/-- The outputs of `{}` in a cycle, from the registers{}. -/\n'
                       'def output (p : Params) {} {} :\n    Result p :=\n{}').format(
            self.name, ' as the asynchronous reset holds them' if ff.reset else '', sargs, args,
            sc.program(out_body, indent=2)))
        self.inputs_out = [(s.name, _lean_ident(s.name), self.width_ref(s.svt)) for s, _ in in_vars]
        self.outputs_out = [(s.name, _lean_ident(s.name), self.width_ref(s.svt)) for s in outputs]
        regs = [(s.name, v.name, self.width_ref(s.svt)) for s, v in state_vars]
        return self._finish(blocks, sequential=True, registers=regs, clock=ff.clock)

    def _finish(self, blocks, sequential, registers, clock=None):
        """Put together the text of the Lean module, with `blocks` after the definitions, and
        return the `ModuleOut`."""
        header = ['/-', 'Generated by sv2lean from `{}` ({}). Do not edit.'.format(self.name,
                                                                                  self.t.loc), '-/']
        imports = ['import SVCore'] + ['import {}'.format(self.tr.module(m, None).lean_module)
                                       for m in self.deps]
        parts = ['\n'.join(header), '\n'.join(imports),
                 '-- Generated code: a binding may be unused, e.g. a choice that no output reads.\n'
                 'set_option linter.unusedVariables false\n\nnamespace {}\n\nopen SVCore'.format(
                     self.ns), self._params_text()]
        parts += [text for _, text, _ in self.defs]
        parts.append(self._wf_text())
        parts += blocks
        parts += self.defs_tail
        parts.append('end {}'.format(self.ns))
        self.param_svts = [(prm.name, field, prm.type.text if prm.type else '', 'BitVec {}'.format(
            sc.atom(svt.w)), svt) for prm, field, svt in self.param_fields]
        defaults = {}

        def closed(name, loc):
            raise invalid(loc, 'the default reads ' + name)
        for prm, field, svt in self.param_fields:
            if prm.default is not None:
                try:
                    term = _ExprLowering(self, closed, static=True).convert(prm.default, svt)
                    defaults[prm.name] = self.closed_term(term)
                except TranslationError:
                    pass
        return ModuleOut(
            name=self.name, ns=self.ns, lean_module=self.ns, loc=str(self.t.loc),
            params=[(n, f, t, lt) for n, f, t, lt, _ in self.param_svts],
            inputs=self.inputs_out, outputs=self.outputs_out,
            choices=[(f, self.export_width(w), d) for f, _, w, d in self.choices],
            props=self.props, sequential=sequential, registers=registers, clock=clock,
            text='\n\n'.join(parts) + '\n', sourcemap=self.sourcemap, deps=list(self.deps),
            untranslated=self.untranslated, ir=self.t, param_svts=self.param_svts,
            param_defaults=defaults,
            port_svts={s.name: s.svt for s in self.signals.values() if s.kind != 'var'},
            wf=[(p, str(l) if l else None, w) for p, l, w in self.wf])


def _child_port_svt(child, port, w):
    """Return the type of port `port` of the instantiated module `child`, at width `w`."""
    return _SVT(w, child.port_svts[port].signed)


def _convert_term(t, src, dst):
    """Return the term `t`, of type `src`, assigned to a variable of type `dst`."""
    w = sc.wmax(src.w, dst.w)
    return _truncate(_extend(t, src.w, w, src.signed), dst.w)


class _ProceduralLowering:
    """Translate an `always_comb` block into `let` bindings.

    The block may hold blocking assignments, `if` statements, descending `for` loops and
    immediate properties. A `_Scope` maps each variable to its current term, and a `_Builder`
    collects the bindings:

    - an assignment binds a fresh name and makes it the variable's current term;
    - an `if` translates both branches from the same state, then binds a multiplexer for every
      variable whose terms differ;
    - the loop `for (int k = start; k >= 0; k--)` becomes an `Op.forDown` over the variables it
      assigns, carried as a tuple, with a static number of iterations;
    - a read of a variable that the block has not assigned yet reads its previous value, which
      becomes a *choice*: an extra input, independent in every instance (see [Procedural code
      and choices](../translation.md#procedural-code-and-choices)).
    """

    def __init__(self, mod, builder, values, runtime_props, names):
        """Prepare the translation of a block of the module that `mod` translates, a
        `_ModuleLowering`.

        `builder` is the `_Builder` that receives the bindings, and `names` the `_Names` that
        gives fresh names for them. `values` maps each module signal driven so far to its
        current term, and receives the values that the block assigns. The block's properties
        are appended to `runtime_props`.
        """
        self.mod, self.b, self.values = mod, builder, values
        self.runtime_props, self.names = runtime_props, names
        self.loops = []
        self.scope = None
        self.choice_of = {}

    def block(self, ac):
        """Translate an `always_comb` block.

        The final value of each variable the block assigns is stored in `values`.
        """
        written = set()
        self.mod._writes(ac.body, set(), written)
        self.scope = _Scope()
        for name in written:
            self.scope.vars[name] = [self.mod.signals[name], _UNSET]
        self.stmt(ac.body, top=True)
        for name in written:
            self.values[name] = self.read(name, ac.loc)

    def env(self, name, loc):
        """Look up a name inside the block.

        The block's own variables give their current value, and other names are looked up in
        the module.
        """
        slot = self.scope.find(name)
        if slot is not None:
            sig, _ = slot
            return _Entry(self.read(name, loc), sig.svt, sig.range, sig)
        return self.mod.module_env(self.values)(name, loc)

    def read(self, name, loc):
        """Return the current value of the procedural variable `name`.

        If the block has not assigned the variable yet, its value is its previous value, which
        is a choice.
        """
        slot = self.scope.find(name)
        if slot[1] is _UNSET:
            slot[1] = self.choice(slot[0])
        return slot[1]

    def choice(self, sig):
        """Return the input that stands for the previous value of `sig`.

        This is used when the block reads a variable before assigning it. The input is
        created on first use and added to the module's choices.
        """
        if sig.name in self.choice_of:
            return self.choice_of[sig.name]
        field = self.mod.names.fresh(_lean_ident(sig.name))
        v = sc.Var(self.names.fresh('{}_prev'.format(sig.name)), sc.TBv(sig.svt.w))
        self.mod.choices.append((field, v.name, sig.svt.w,
                                 '`{}` before the block assigns it ({}): its previous value'.format(
                                     sig.name, sig.loc)))
        self.choice_of[sig.name] = v
        return v

    def el(self):
        """Return an expression translator for the current scope and loops."""
        return _ExprLowering(self.mod, self.env, self.loops)

    def stmt(self, s, top=False):
        """Translate a statement.

        `top` says whether the statement is outside any `if` or loop, which is the only place
        an immediate assertion is supported.
        """
        if isinstance(s, ir.Block):
            outer = self.scope
            self.scope = _Scope(outer)
            for v in s.decls:
                svt, rng = self.mod.svtype(v.type, 'variable {}'.format(v.name), v.name)
                self.scope.vars[v.name] = [_Signal(v.name, 'local', svt, rng,
                                                   self.mod.width_ref(svt), v.loc), _UNSET]
            for x in s.stmts:
                self.stmt(x, top=top)
            self.scope = outer
        elif isinstance(s, ir.Assign):
            if s.nonblocking:
                raise unsupported(s.loc, 'nonblocking assignment in always_comb')
            self.assign(s)
        elif isinstance(s, ir.If):
            self.if_(s)
        elif isinstance(s, ir.ForDown):
            self.loop(s)
        elif isinstance(s, ir.Prop):
            if not top or self.loops:
                raise unsupported(s.loc, 'property inside a conditional or a loop')
            if s.flavor not in ('assert', 'assume', 'cover'):
                raise unsupported(s.loc, 'property ' + s.flavor)
            v = self.b.bind(s.label, self.el().cond(s.expr))
            field = self.mod.prop_field(_lean_ident(s.label), 'BitVec 1', v, '`{}: {} ({})` ({}): '
                                        '1 if it holds'.format(s.label, s.flavor, _text(s.expr),
                                                               s.loc))
            self.runtime_props.append((PropInfo((), s.label, s.flavor, False, None, str(s.loc),
                                                _text(s.expr), s.labeled, (field,)), v))
        else:
            raise unsupported(getattr(s, 'loc', None), 'statement {}'.format(type(s).__name__))

    def assign(self, s):
        """Translate a blocking assignment, to a whole variable or to one bit of it."""
        lhs = s.lhs
        name = lhs.name if isinstance(lhs, ir.Ident) else lhs.base
        slot = self.scope.find(name)
        if slot is None:
            raise invalid(s.loc, 'assignment to {}, which the block does not own'.format(name))
        sig = slot[0]
        el = self.el()
        if isinstance(lhs, ir.Ident):
            slot[1] = self.b.bind(_lean_ident(name), el.convert(s.rhs, sig.svt))
            return
        # x[i] = rhs: a bit write; out of range it has no effect, as in SV.
        if sig.range is None:
            raise unsupported(s.loc, 'select of {}, which has no declared packed range'.format(
                name))
        rhs = el.convert(s.rhs, _SVT(sc.WNum(1), False))
        if self.mod.is_static(lhs.index):
            idx = self.mod.static_bv32(lhs.index, 'the index', 'idx_' + name)
            t_i, signed = sc.Lit(idx, sc.WNum(32)), True
        else:
            t_i, svt_i = el.value(lhs.index)
            signed = svt_i.signed
        if not sig.range.lsb_zero:
            raise unsupported(s.loc, 'bit write to {}, whose range does not end at 0'.format(name))
        self.mod.obligation('rangeDesc {} {}'.format(_arg(sig.range.msb), _arg(sig.range.lsb)),
                            s.loc, 'the range of {} descends'.format(name))
        old = self.read(name, s.loc)
        slot[1] = self.b.bind(_lean_ident(name), sc.BitWrite(signed, old, t_i, rhs))

    def slots(self):
        """Return the name and slot of every variable in scope, innermost scope first."""
        out, sc_ = [], self.scope
        while sc_ is not None:
            out += list(sc_.vars.items())
            sc_ = sc_.parent
        return out

    def snapshot(self):
        """Save the current value of every variable in scope, to be put back with `restore`."""
        return [(slot, slot[1]) for _, slot in self.slots()]

    def restore(self, snap):
        """Put back the variable values saved by `snapshot`."""
        for slot, value in snap:
            slot[1] = value

    def if_(self, s):
        """Translate an `if` statement.

        Both branches are translated. Each variable that ends up with different values in
        the two branches is then given a multiplexer that picks one by the condition.
        """
        c = self.b.bind('cond', self.el().cond(s.cond))
        before = self.snapshot()
        self.stmt(s.then)
        after_then = [(slot, slot[1]) for slot, _ in before]
        self.restore(before)
        if s.els is not None:
            self.stmt(s.els)
        after_else = [(slot, slot[1]) for slot, _ in before]
        names = {id(slot): name for name, slot in self.slots()}
        for (slot, a), (_, b) in zip(after_then, after_else):
            if a is b:
                slot[1] = a
                continue
            if a is _UNSET:
                a = self.choice(slot[0])
            if b is _UNSET:
                b = self.choice(slot[0])
            slot[1] = self.b.bind(_lean_ident(names.get(id(slot), slot[0].name)), sc.Mux(c, a, b))

    def loop(self, s):
        """Translate a descending `for` loop to a `forDown` term.

        The loop state holds the outer variables that the loop body assigns. The number of
        iterations is a Lean definition over the parameters.
        """
        start, svt = self.mod.static(s.start)
        if svt.w != sc.WNum(32):
            raise unsupported(s.loc, 'loop start that is not a 32-bit expression')
        start_t = self.mod.static_def(start, 'start_' + s.var, s.loc,
                                      'the start of the loop `for ({})` ({})'.format(s.header,
                                                                                    s.loc))
        count = self.mod.define('count_' + s.var, lambda n: (
            'def {} (p : Params) : Nat :=\n  Op.forDownCount {}').format(
            n, _arg(start_t)), s.loc, 'the iterations of the loop `for ({})` ({})'.format(
                s.header, s.loc))
        count_t = '{} p'.format(count)
        # The variables the loop carries: those it assigns that live outside it, in the order
        # in which the body first mentions them.
        body_written = set()
        self.mod._writes(s.body, {s.var}, body_written)
        carried = [n for n in _mentions(s.body) if n in body_written and
                   self.scope.find(n) is not None]
        carried = list(dict.fromkeys(carried))
        init = [self.read(n, s.loc) for n in carried]
        k = sc.Var(self.names.fresh(_lean_ident(s.var)), sc.TBv(sc.WNum(32)))
        state_ty = sc.tuple_type([v.ty for v in init])
        st = sc.Var(self.names.fresh('s'), state_ty)
        outer_b = self.b
        self.b = _Builder(self.names)
        self.scope = _Scope(self.scope)
        self.scope.vars[s.var] = [_Signal(s.var, 'loopvar', _SVT(sc.WNum(32), True), None,
                                          ('num', 32), s.loc), k]
        for idx, n in enumerate(carried):
            slot = self.scope.parent.find(n)
            self.scope.vars[n] = [slot[0], self.b.bind(_lean_ident(n), sc.project(st, len(carried),
                                                                                   idx))]
        self.loops.append(_Loop(s.var, '{}\''.format(s.var), count_t))
        self.stmt(s.body)
        self.loops.pop()
        result = sc.tuple_term([self.scope.vars[n][1] for n in carried])
        body = self.b.wrap(result)
        self.scope = self.scope.parent
        self.b = outer_b
        out = self.b.bind('s', sc.ForDown(count_t, sc.tuple_term(init), k.name, st.name, body))
        for idx, n in enumerate(carried):
            slot = self.scope.find(n)
            slot[1] = self.b.bind(_lean_ident(n), sc.project(out, len(carried), idx))


class _NextStateLowering:
    """Translate the body of an `always_ff` block into the next values of the registers.

    The body may hold nonblocking assignments to registers and `if` statements. Every
    assignment reads the values from before the clock edge, and the next value of a register
    that no assignment reaches is its current value.
    """

    def __init__(self, mod, builder, raw):
        """Prepare the translation of the block of the module that `mod` translates, a
        `_ModuleLowering`.

        `builder` is the `_Builder` that receives the bindings, and `raw` maps each register
        and input to its term, the value before the clock edge.
        """
        self.mod, self.b, self.raw = mod, builder, raw

    def env(self, name, loc):
        """Look up a name in an `always_ff` block.

        Registers and inputs give their value before the clock edge, and parameters are
        allowed. Any other signal is an error.
        """
        if name in self.raw:
            s = self.mod.signals[name]
            return _Entry(self.raw[name], s.svt, s.range, s)
        if name in self.mod.signals:
            raise unsupported(loc, 'the next state reads {}, which is not a register or an '
                              'input'.format(name))
        return self.mod.static_env(name, loc)

    def stmt(self, s, nxt):
        """Translate a statement of an `always_ff` block.

        `nxt` maps each register to its next value before the statement. The map after the
        statement is returned.
        """
        if isinstance(s, ir.Block):
            if s.decls:
                raise unsupported(s.loc, 'declarations in always_ff')
            for x in s.stmts:
                nxt = self.stmt(x, nxt)
            return nxt
        if isinstance(s, ir.Assign):
            if not s.nonblocking or not isinstance(s.lhs, ir.Ident):
                raise unsupported(s.loc, 'always_ff statement other than `reg <= value`')
            sig = self.mod.signals[s.lhs.name]
            nxt = dict(nxt)
            nxt[sig.name] = self.b.bind(_lean_ident(sig.name) + '_d', _ExprLowering(
                self.mod, self.env).convert(s.rhs, sig.svt))
            return nxt
        if isinstance(s, ir.If):
            c = self.b.bind('cond', _ExprLowering(self.mod, self.env).cond(s.cond))
            a = self.stmt(s.then, nxt)
            b = self.stmt(s.els, nxt) if s.els is not None else nxt
            out = dict(nxt)
            for name in nxt:
                if a[name] is not b[name]:
                    out[name] = self.b.bind(_lean_ident(name) + '_d', sc.Mux(c, a[name], b[name]))
            return out
        raise unsupported(getattr(s, 'loc', None), 'statement {} in always_ff'.format(
            type(s).__name__))


def _mentions(node):
    """Return the names that `node` reads or assigns, in source order.

    The right-hand side of an assignment comes before its target.
    """
    out = []
    if isinstance(node, ir.Ident):
        return [node.name]
    if isinstance(node, (ir.BitSel, ir.PartSel)):
        out.append(node.base)
    if isinstance(node, ir.Assign):
        rhs = _mentions(node.rhs)
        lhs = _mentions(node.lhs)
        return rhs + lhs
    if dataclasses.is_dataclass(node) and not isinstance(node, ir.TypeSpec):
        for f in dataclasses.fields(node):
            v = getattr(node, f.name)
            for x in (v if isinstance(v, tuple) else [v]):
                if dataclasses.is_dataclass(x) and type(x).__module__ == ir.__name__:
                    out += _mentions(x)
    return out


def _text(e):
    """Return a compact SystemVerilog rendering of the expression `e`, for doc comments and
    messages."""
    if isinstance(e, ir.Ident):
        return e.name
    if isinstance(e, ir.IntLit):
        return e.text
    if isinstance(e, ir.Fill):
        return "'{}".format(e.bit)
    if isinstance(e, ir.Unary):
        return '{}{}'.format(e.op, _paren(e.x))
    if isinstance(e, ir.Binary):
        return '{} {} {}'.format(_paren(e.l), e.op, _paren(e.r))
    if isinstance(e, ir.Cond):
        return '{} ? {} : {}'.format(_paren(e.c), _paren(e.t), _paren(e.e))
    if isinstance(e, ir.Concat):
        return '{' + ', '.join(_text(x) for x in e.parts) + '}'
    if isinstance(e, ir.Repl):
        return '{' + _text(e.count) + '{' + _text(e.x) + '}}'
    if isinstance(e, ir.BitSel):
        return '{}[{}]'.format(e.base, _text(e.index))
    if isinstance(e, ir.PartSel):
        return '{}[{}:{}]'.format(e.base, _text(e.msb), _text(e.lsb))
    if isinstance(e, ir.Cast):
        to = e.to if isinstance(e.to, str) else e.to.text
        return "{}'({})".format(to, _text(e.x))
    return '?'


def _paren(e):
    """Return `_text(e)`, in parentheses unless `e` is an atom such as a name."""
    s = _text(e)
    return s if isinstance(e, (ir.Ident, ir.IntLit, ir.Fill, ir.BitSel, ir.PartSel, ir.Concat,
                               ir.Cast)) else '(' + s + ')'


class Translator:
    """Translate a module from the parametric IR to SVCore."""

    def __init__(self, reader):
        """Create a translator for the modules that `reader`, a
        [`Reader`][sv2lean.slang_source.Reader], builds the AST of.
        """
        self.reader = reader
        self.done, self.active = {}, []

    def module(self, name, loc):
        """Translate the module called `name` and return its
        [`ModuleOut`][sv2lean.lower.ModuleOut], or return the earlier result if it was
        already translated.

        The modules that it instantiates are translated as well, before it. Each result is
        recorded in `done`, which maps the name of each module translated so far to its
        `ModuleOut`.

        `loc` is where the module is instantiated, or None for a top module, and is used in
        error messages. A module that instantiates itself, directly or through other modules,
        is an error.
        """
        if name in self.done:
            return self.done[name]
        if name in self.active:
            raise invalid(loc, 'recursive instantiation of {}'.format(name))
        self.active.append(name)
        try:
            pmod = self.reader.module(name)
            ml = _ModuleLowering(self, pmod)
            ml.defs_tail = []
            out = ml.lower()
        finally:
            self.active.pop()
        self.done[name] = out
        return out

    def order(self):
        """Return the translated modules, each after those it instantiates.

        This is the order in which they are written.
        """
        out, seen = [], set()

        def visit(name):
            if name in seen:
                return
            seen.add(name)
            for d in self.done[name].deps:
                visit(d)
            out.append(self.done[name])
        for name in sorted(self.done):
            visit(name)
        return out
