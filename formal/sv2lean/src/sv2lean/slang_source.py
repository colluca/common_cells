# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Parse SystemVerilog sources with slang and build an AST of each module that keeps its
parameters.

[`Sources`][sv2lean.slang_source.Sources] parses the files into slang's syntax trees and finds
the modules and packages they declare. [`Reader`][sv2lean.slang_source.Reader] then builds the
AST of a module from its syntax tree.
"""

import shlex
from pathlib import Path

import pyslang
from pyslang import driver, parsing, syntax

from . import parametric_ir as ir
from .diagnostics import INPUT, INVALID, Loc, TranslationError, invalid, unsupported

SK = syntax.SyntaxKind


def _kind_name(node):
    """Return the name of a syntax node's kind, e.g. `ModuleDeclaration`."""
    return str(node.kind).split('.')[-1]


def _present(tok):
    """Return `tok`, or None if it is an optional token that is absent from the source."""
    if tok is None or tok.isMissing or str(tok.kind) == 'TokenKind.Unknown':
        return None
    return tok


def _items(seplist):
    """Return the nodes of a slang syntax list, leaving out separator tokens such as commas."""
    return [n for n in (seplist or []) if not isinstance(n, parsing.Token)]


class Sources:
    """The SystemVerilog sources, parsed with slang.

    The sources are read with slang's own driver, so a command file, its include directories
    and defines, and `-D` options behave exactly as with the `slang` command. Each file is its
    own compilation unit.

    The sources are only preprocessed and parsed, never elaborated. Parsing gives slang's
    syntax tree, which is close to a concrete syntax tree (CST): it records the source as
    written, token by token, with names not yet resolved and parameters not yet evaluated.
    `trees` holds one syntax tree per file, and `modules` and `packages` map each declared
    name to the syntax node of its declaration within those trees.
    """

    def __init__(self, flist=None, files=(), defines=(), base=None):
        """Read and parse the sources with slang's driver.

        `flist` is a slang command file, read as with `-F`; `files` are extra source files.
        `defines` (each `NAME` or `NAME=VALUE`) are applied as `-D` options. `base` is the
        directory that source locations are reported relative to; without it, locations use
        absolute paths.

        Raises a `TranslationError` if slang cannot read the sources, if a file has a syntax
        error, or if a module or package is declared twice.
        """
        self.base = Path(base).resolve() if base else None
        args = ['slang']
        if flist:
            args += ['-F', str(Path(flist).resolve())]
        args += ['-D' + d for d in defines]
        args += [str(Path(f).resolve()) for f in files]
        d = driver.Driver()
        d.addStandardArgs()
        if not (d.parseCommandLine(shlex.join(args)) and d.processOptions() and
                d.parseAllSources()):
            raise TranslationError(None, 'slang could not read the sources ({})'.format(
                ' '.join(args[1:])), INPUT)
        self.driver = d
        self.sm = d.sourceManager
        self.trees = list(d.syntaxTrees)
        self.args = args[1:]
        for tree in self.trees:
            errors = [x for x in tree.diagnostics if x.isError()]
            if errors:
                raise TranslationError(self._loc_at(errors[0].location),
                                       'syntax error: {}'.format(self._message(errors[0])),
                                       INVALID)
        # The declared modules and packages, by name. A name declared twice is checked here:
        # slang reports it (DuplicateDefinition) only when it elaborates the design, which
        # sv2lean never does.
        self.modules, self.packages = {}, {}
        for tree in self.trees:
            for member in tree.root.members:
                if member.kind == SK.ModuleDeclaration:
                    table = self.modules
                elif member.kind == SK.PackageDeclaration:
                    table = self.packages
                else:
                    continue
                name = member.header.name.valueText
                if name in table:
                    raise invalid(self.loc(member), '{} is declared twice (also at {})'.format(
                        name, self.loc(table[name])))
                table[name] = member

    def _message(self, diag):
        try:
            return pyslang.DiagnosticEngine.reportAll(self.sm, [diag]).strip()
        except Exception:  # the formatter is a convenience only
            return str(diag.code)

    def files(self):
        """Return the absolute paths of all files read, including included files, sorted."""
        found = set()
        for buf in self.sm.getAllBuffers():
            path = self.sm.getFullPath(buf)
            if path and Path(str(path)).is_file():
                found.add(str(Path(str(path)).resolve()))
        return sorted(found)

    def _loc_at(self, location):
        """Return the file, line and column of a position that slang reports, such as the
        position of a token or of a diagnostic. Positions inside a macro expansion are
        traced back to where the text was written.
        """
        orig = self.sm.getFullyOriginalLoc(location)
        path = Path(str(self.sm.getFullPath(orig.buffer)) or '<unknown>')
        if self.base:
            try:
                path = path.resolve().relative_to(self.base)
            except ValueError:
                pass
        return Loc(str(path), self.sm.getLineNumber(orig), self.sm.getColumnNumber(orig))

    def loc(self, node):
        """Return the location of a node of slang's syntax tree, taken at its first token."""
        return self._loc_at(node.getFirstToken().location)


def _tokens(node):
    """Yield the tokens of a node of slang's syntax tree, in source order."""
    if node is None:
        return
    if isinstance(node, parsing.Token):
        yield node
        return
    for i in range(len(node)):
        yield from _tokens(node[i])


def _text(node):
    """Return the source text of a node of slang's syntax tree, on one line and without
    comments."""
    out = []
    for tok in _tokens(node):
        if tok.isMissing:
            continue
        if out and any(str(t.kind).split('.')[-1] in ('Whitespace', 'EndOfLine', 'LineComment',
                                                     'BlockComment') for t in tok.trivia):
            out.append(' ')
        out.append(tok.rawText)
    return ''.join(out).strip()


# Reader -------------------------------------------------------------------------------------

_BINARY = {
    SK.AddExpression: '+', SK.SubtractExpression: '-', SK.BinaryAndExpression: '&',
    SK.BinaryOrExpression: '|', SK.BinaryXorExpression: '^', SK.EqualityExpression: '==',
    SK.InequalityExpression: '!=', SK.LessThanExpression: '<',
    SK.LessThanEqualExpression: '<=', SK.GreaterThanExpression: '>',
    SK.GreaterThanEqualExpression: '>=', SK.LogicalAndExpression: '&&',
    SK.LogicalOrExpression: '||'}
_UNARY = {
    SK.UnaryBitwiseNotExpression: '~', SK.UnaryLogicalNotExpression: '!',
    SK.UnaryMinusExpression: '-', SK.UnaryPlusExpression: '+',
    SK.UnaryBitwiseOrExpression: '|', SK.UnaryBitwiseAndExpression: '&'}
_INTEGRAL = {
    SK.LogicType: 'logic', SK.BitType: 'bit', SK.RegType: 'reg', SK.IntType: 'int',
    SK.IntegerType: 'integer', SK.ByteType: 'byte', SK.ShortIntType: 'shortint',
    SK.LongIntType: 'longint'}
_PROPS = {SK.ImmediateAssertStatement: 'assert', SK.ImmediateAssumeStatement: 'assume',
          SK.ImmediateCoverStatement: 'cover'}
_MESSAGES = ('$error', '$fatal', '$warning', '$info', '$display')


class Reader:
    """Turn the syntax tree of a module into an abstract syntax tree (AST) that keeps its
    parameters.

    slang can also give an AST, but only by elaborating the design, which fixes every
    parameter to a value and so describes one instance of a module. The reader instead
    builds its AST directly from slang's syntax tree, so parameters stay symbolic and the
    AST describes the module for all parameter values. [`parametric_ir`][sv2lean.parametric_ir]
    defines the nodes in this AST.

    The reader handles every node it is given: a construct it does not support raises a
    `TranslationError` at its location instead of being skipped.
    """

    def __init__(self, sources):
        """Create a reader for the modules declared in `sources`, of type
        [`Sources`][sv2lean.slang_source.Sources].
        """
        self.src = sources

    def _loc(self, node):
        """Return the location of a node of slang's syntax tree."""
        return self.src.loc(node)

    def module(self, name):
        """Build the AST of the module called `name` and return it."""
        if name not in self.src.modules:
            raise TranslationError(None, 'module {} is not declared in the sources'.format(name),
                                   INPUT)
        node = self.src.modules[name]
        hdr = node.header
        loc = self._loc(node)
        if node.attributes and len(node.attributes):
            raise unsupported(loc, 'attributes on a module')
        imports = []
        for imp in _items(hdr.imports):
            for it in _items(imp.items):
                imports.append(_text(it))
        params = []
        if hdr.parameters is not None:
            local = False
            for decl in _items(hdr.parameters.declarations):
                if _present(decl.keyword):
                    local = decl.keyword.valueText == 'localparam'
                params += self._params(decl, local)
        ports = self._ports(hdr.ports, loc)
        body = []
        for member in node.members:
            body += self._member(member, has_param_list=hdr.parameters is not None)
        return ir.ParametricModule(name, loc, str(loc.file), imports, params, ports, body)

    # Declarations -----------------------------------------------------------------------

    def _params(self, decl, local):
        if decl.kind == SK.TypeParameterDeclaration:
            raise unsupported(self._loc(decl), 'type parameter (value parameters only)')
        if decl.kind != SK.ParameterDeclaration:
            raise unsupported(self._loc(decl), 'parameter declaration ' + _kind_name(decl))
        typ = self._type(decl.type)
        out = []
        for d in _items(decl.declarators):
            if d.dimensions and len(_items(d.dimensions)):
                raise unsupported(self._loc(d), 'unpacked parameter dimensions')
            default = self._expr(d.initializer.expr) if d.initializer is not None else None
            if typ is not None and not typ.keyword and not typ.dims and typ.signed is None:
                typ_ = None     # no type at all: implicitly typed
            else:
                typ_ = typ
            out.append(ir.Param(self._loc(d), d.name.valueText, local, typ_, default,
                                _text(decl)))
        return out

    def _type(self, node):
        """Build the AST of a data type, such as `logic signed [W-1:0]`, from its node in
        slang's syntax tree. Return None if there is no type.

        Only integral types with at most one packed dimension are supported.
        """
        if node is None:
            return None
        loc = self._loc(node) if node.getFirstToken() is not None and \
            not node.getFirstToken().isMissing else None
        if node.kind in _INTEGRAL:
            keyword = _INTEGRAL[node.kind]
        elif node.kind == SK.ImplicitType:
            keyword = ''
        else:
            raise unsupported(loc, 'data type {} ({})'.format(_text(node), _kind_name(node)))
        signed = None
        if _present(node.signing):
            signed = node.signing.valueText == 'signed'
        dims = []
        for dim in _items(node.dimensions):
            spec = dim.specifier
            if spec is None or spec.kind != SK.RangeDimensionSpecifier or \
                    spec.selector.kind != SK.SimpleRangeSelect:
                raise unsupported(self._loc(dim), 'packed dimension {}'.format(_text(dim)))
            dims.append((self._expr(spec.selector.left), self._expr(spec.selector.right)))
        if len(dims) > 1:
            raise unsupported(loc, 'multiple packed dimensions')
        if dims and keyword in ('int', 'integer', 'byte', 'shortint', 'longint'):
            raise invalid(loc, 'packed dimensions on {}'.format(keyword))
        return ir.TypeSpec(loc, keyword, signed, tuple(dims), _text(node))

    def _ports(self, ports, loc):
        if ports is None:
            return []
        if ports.kind != SK.AnsiPortList:
            raise unsupported(self._loc(ports), 'non-ANSI port list')
        out = []
        for p in _items(ports.ports):
            if p.kind != SK.ImplicitAnsiPort:
                raise unsupported(self._loc(p), 'port ' + _kind_name(p))
            h = p.header
            if h.kind == SK.VariablePortHeader:
                if _present(h.constKeyword) or _present(h.varKeyword):
                    raise unsupported(self._loc(p), 'const or var port')
            elif h.kind == SK.NetPortHeader:
                if _present(h.netType) and h.netType.valueText != 'wire':
                    raise unsupported(self._loc(p), 'net type ' + h.netType.valueText)
            else:
                raise unsupported(self._loc(p), 'port header ' + _kind_name(h))
            if not _present(h.direction):
                raise unsupported(self._loc(p), 'port without a direction (inherited)')
            direction = h.direction.valueText
            if direction not in ('input', 'output'):
                raise unsupported(self._loc(p), direction + ' port')
            if p.declarator.dimensions and len(_items(p.declarator.dimensions)):
                raise unsupported(self._loc(p), 'unpacked port dimensions')
            if p.declarator.initializer is not None:
                raise unsupported(self._loc(p), 'port with a default value')
            typ = self._type(h.dataType)
            if typ.keyword == '':
                typ = ir.TypeSpec(typ.loc, 'logic', typ.signed, typ.dims, typ.text)
            out.append(ir.Port(self._loc(p), p.declarator.name.valueText, direction, typ))
        return out

    # Module items -----------------------------------------------------------------------

    def _member(self, m, has_param_list):
        loc = self._loc(m)
        if getattr(m, 'attributes', None) is not None and len(m.attributes):
            raise unsupported(loc, 'attributes')
        k = m.kind
        if k == SK.EmptyMember:
            return []
        if k == SK.DataDeclaration:
            return self._vars(m)
        if k == SK.NetDeclaration:
            if m.netType.valueText != 'wire' or m.strength is not None or m.delay is not None:
                raise unsupported(loc, 'net declaration ' + _text(m))
            typ = self._type(m.type)
            if typ.keyword == '':
                typ = ir.TypeSpec(typ.loc, 'logic', typ.signed, typ.dims, typ.text)
            out = []
            for d in _items(m.declarators):
                if d.initializer is not None:
                    raise unsupported(self._loc(d), 'net declaration assignment')
                if d.dimensions and len(_items(d.dimensions)):
                    raise unsupported(self._loc(d), 'unpacked dimensions')
                out.append(ir.VarDecl(self._loc(d), d.name.valueText, typ))
            return out
        if k == SK.ParameterDeclarationStatement:
            # In a module with a parameter port list, a body `parameter` is a localparam.
            decl = m.parameter
            kw = decl.keyword.valueText if _present(decl.keyword) else 'parameter'
            return self._params(decl, kw == 'localparam' or has_param_list)
        if k == SK.ContinuousAssign:
            if m.strength is not None or m.delay is not None:
                raise unsupported(loc, 'drive strength or delay')
            out = []
            for a in _items(m.assignments):
                if a.kind != SK.AssignmentExpression:
                    raise unsupported(self._loc(a), 'continuous assignment ' + _kind_name(a))
                out.append(ir.ContAssign(self._loc(a), self._lvalue(a.left), self._expr(a.right)))
            return out
        if k == SK.AlwaysCombBlock:
            return [ir.AlwaysComb(loc, self._stmt(m.statement))]
        if k == SK.AlwaysFFBlock:
            return [self._always_ff(m)]
        if k == SK.InitialBlock:
            return [self._initial(m)]
        if k == SK.HierarchyInstantiation:
            return self._instances(m)
        if k in (SK.AssertPropertyStatement, SK.AssumePropertyStatement,
                 SK.CoverPropertyStatement):
            raise unsupported(loc, 'concurrent property ' + _text(m))
        if k == SK.ConcurrentAssertionMember:
            st = m.statement
            label = st.label.name.valueText if st.label is not None else 'prop_L{}'.format(
                loc.line)
            flavor = {SK.AssertPropertyStatement: 'assert', SK.AssumePropertyStatement: 'assume',
                      SK.CoverPropertyStatement: 'cover'}.get(st.kind, _kind_name(st))
            return [ir.ConcurrentProp(loc, flavor, label, _text(m))]
        raise unsupported(loc, 'module item {} ({})'.format(_kind_name(m), _text(m)[:80]))

    def _vars(self, m):
        if m.modifiers and len(m.modifiers):
            raise unsupported(self._loc(m), 'declaration modifiers ' + _text(m.modifiers))
        typ = self._type(m.type)
        out = []
        for d in _items(m.declarators):
            if d.initializer is not None:
                raise unsupported(self._loc(d), 'variable with an initializer (it is set once, '
                                  'at time zero)')
            if d.dimensions and len(_items(d.dimensions)):
                raise unsupported(self._loc(d), 'unpacked dimensions')
            out.append(ir.VarDecl(self._loc(d), d.name.valueText, typ))
        return out

    def _always_ff(self, m):
        loc = self._loc(m)
        st = m.statement
        if st.kind != SK.TimingControlStatement or \
                st.timingControl.kind != SK.EventControlWithExpression:
            raise unsupported(loc, 'always_ff without an event control @(...)')
        events = []

        def collect(e):
            if e.kind == SK.ParenthesizedEventExpression:
                collect(e.expr)
            elif e.kind == SK.BinaryEventExpression:
                collect(e.left)
                collect(e.right)
            elif e.kind == SK.SignalEventExpression and e.iffClause is None and \
                    _present(e.edge) and e.edge.valueText in ('posedge', 'negedge') and \
                    e.expr.kind == SK.IdentifierName:
                events.append((e.edge.valueText, e.expr.identifier.valueText))
            else:
                raise unsupported(self._loc(e), 'event expression ' + _text(e))
        collect(st.timingControl.expr)
        clocks = [n for edge, n in events if edge == 'posedge']
        if not events or len(events) > 2 or not clocks:
            raise unsupported(loc, 'event control ' + _text(st.timingControl))
        clock = clocks[0]
        reset = None
        others = [(edge, n) for edge, n in events if n != clock]
        if len(others) != len(events) - 1:
            raise unsupported(loc, 'event control ' + _text(st.timingControl))
        if others:
            reset = (others[0][1], others[0][0])
        return ir.AlwaysFF(loc, clock, reset, self._stmt(st.statement))

    def _initial(self, m):
        loc = self._loc(m)
        st = m.statement
        stmts = [st]
        if st.kind == SK.SequentialBlockStatement:
            stmts = [s for s in _items(st.items)]
        props = []
        for s in stmts:
            if s.kind not in _PROPS:
                raise unsupported(self._loc(s), 'statement in an initial block other than an '
                                  'immediate assertion or assumption: ' + _text(s)[:80])
            props.append(self._prop(s))
        return ir.Initial(loc, tuple(props))

    def _instances(self, m):
        module = m.type.valueText
        params = []
        if m.parameters is not None:
            for a in _items(m.parameters.parameters):
                if a.kind != SK.NamedParamAssignment:
                    raise unsupported(self._loc(a), 'parameter assignment by position')
                if a.expr is None:
                    raise unsupported(self._loc(a), 'empty parameter assignment')
                params.append((a.name.valueText, self._expr(a.expr)))
        out = []
        for inst in _items(m.instances):
            if inst.decl is None:
                raise unsupported(self._loc(inst), 'instance without a name')
            if inst.decl.dimensions and len(_items(inst.decl.dimensions)):
                raise unsupported(self._loc(inst), 'array of instances')
            conns = []
            for c in _items(inst.connections):
                if c.kind == SK.EmptyPortConnection:
                    continue
                if c.kind != SK.NamedPortConnection:
                    raise unsupported(self._loc(c), 'port connection ' + _kind_name(c))
                e = c.expr
                if e is None:
                    conns.append((c.name.valueText, None))
                    continue
                while e.kind in (SK.SimplePropertyExpr, SK.SimpleSequenceExpr):
                    if e.kind == SK.SimpleSequenceExpr and e.repetition is not None:
                        raise unsupported(self._loc(e), 'sequence in a port connection')
                    e = e.expr
                conns.append((c.name.valueText, self._expr(e)))
            out.append(ir.Instance(self._loc(inst), module, inst.decl.name.valueText,
                                   tuple(params), tuple(conns)))
        return out

    # Statements -------------------------------------------------------------------------

    def _stmt(self, s):
        """Build the AST of a procedural statement from its node in slang's syntax tree."""
        loc = self._loc(s)
        k = s.kind
        if getattr(s, 'attributes', None) is not None and len(s.attributes):
            raise unsupported(loc, 'attributes on a statement')
        if k == SK.SequentialBlockStatement:
            decls, stmts = [], []
            for it in _items(s.items):
                if it.kind == SK.DataDeclaration:
                    if stmts:
                        raise unsupported(self._loc(it), 'declaration after a statement')
                    decls += self._vars(it)
                else:
                    stmts.append(self._stmt(it))
            return ir.Block(loc, tuple(decls), tuple(stmts))
        if getattr(s, 'label', None) is not None and k not in _PROPS:
            raise unsupported(loc, 'statement label')
        if k == SK.ExpressionStatement:
            e = s.expr
            if e.kind in (SK.AssignmentExpression, SK.NonblockingAssignmentExpression):
                return ir.Assign(loc, self._lvalue(e.left), self._expr(e.right),
                                 e.kind == SK.NonblockingAssignmentExpression)
            raise unsupported(loc, 'expression statement ' + _text(s)[:80])
        if k == SK.ConditionalStatement:
            if _present(s.uniqueOrPriority):
                raise unsupported(loc, s.uniqueOrPriority.valueText + ' if')
            conds = _items(s.predicate.conditions)
            if len(conds) != 1 or conds[0].matchesClause is not None:
                raise unsupported(loc, 'conditional predicate ' + _text(s.predicate))
            els = self._stmt(s.elseClause.clause) if s.elseClause is not None else None
            return ir.If(loc, self._expr(conds[0].expr), self._stmt(s.statement), els)
        if k == SK.ForLoopStatement:
            return self._for(s)
        if k in _PROPS:
            return self._prop(s)
        if k == SK.EmptyStatement:
            return ir.Block(loc, (), ())
        raise unsupported(loc, 'statement {} ({})'.format(_kind_name(s), _text(s)[:80]))

    def _prop(self, s):
        loc = self._loc(s)
        if s.delay is not None:
            raise unsupported(loc, 'deferred immediate assertion')
        action = s.action
        if action is not None:
            parts = [action.statement] + ([action.elseClause.clause]
                                          if action.elseClause is not None else [])
            for part in parts:
                if part is None or part.kind == SK.EmptyStatement:
                    continue
                if part.kind == SK.ExpressionStatement and \
                        part.expr.kind == SK.InvocationExpression and \
                        _text(part.expr.left) in _MESSAGES:
                    continue    # a message only: the property's truth is unchanged
                raise unsupported(self._loc(part), 'action block ' + _text(part)[:80])
        label = s.label.name.valueText if s.label is not None else None
        expr = s.expr
        while expr.kind == SK.ParenthesizedExpression:
            expr = expr.expression
        return ir.Prop(loc, _PROPS[s.kind], label or 'prop_L{}_C{}'.format(loc.line, loc.col),
                       self._expr(expr), label is not None)

    def _for(self, s):
        """Build the AST of a `for` loop from its node in slang's syntax tree.

        Only loops of the form `for (int k = start; k >= 0; k--) body` are supported, and
        the body must not assign `k`.
        """
        loc = self._loc(s)
        header = '{}; {}; {}'.format(', '.join(_text(i) for i in _items(s.initializers)),
                                     _text(s.stopExpr) if s.stopExpr is not None else '',
                                     ', '.join(_text(x) for x in _items(s.steps)))
        bad = unsupported(loc, 'loop header ({}): only `for (int k = start; k >= 0; k--)` is '
                               'translated'.format(header))
        inits = _items(s.initializers)
        steps = _items(s.steps)
        if len(inits) != 1 or len(steps) != 1 or s.stopExpr is None:
            raise bad
        init = inits[0]
        if init.kind != SK.ForVariableDeclaration or _present(init.varKeyword) or \
                init.type is None or init.type.kind != SK.IntType or \
                _present(init.type.signing) or init.declarator.initializer is None or \
                (init.declarator.dimensions and len(_items(init.declarator.dimensions))):
            raise bad
        var = init.declarator.name.valueText
        stop, step = s.stopExpr, steps[0]
        ok_stop = (stop.kind == SK.GreaterThanEqualExpression and
                   stop.left.kind == SK.IdentifierName and
                   stop.left.identifier.valueText == var and
                   stop.right.kind == SK.IntegerLiteralExpression and
                   stop.right.literal.valueText == '0')
        ok_step = (step.kind in (SK.PostdecrementExpression, SK.UnaryPredecrementExpression) and
                   step.operand.kind == SK.IdentifierName and
                   step.operand.identifier.valueText == var)
        if not (ok_stop and ok_step):
            raise bad
        return ir.ForDown(loc, var, self._expr(init.declarator.initializer.expr),
                          self._stmt(s.statement), header)

    def _lvalue(self, e):
        """Build the AST of the target of an assignment from its node in slang's syntax tree.

        The target must be a name or a bit-select.
        """
        x = self._expr(e)
        if not isinstance(x, (ir.Ident, ir.BitSel)):
            raise unsupported(self._loc(e), 'assignment target ' + _text(e))
        return x

    # Expressions ------------------------------------------------------------------------

    def _expr(self, e):
        """Build the AST of an expression from its node in slang's syntax tree."""
        loc = self._loc(e)
        k = e.kind
        if k == SK.ParenthesizedExpression:
            return self._expr(e.expression)
        if k == SK.IdentifierName:
            return ir.Ident(loc, e.identifier.valueText)
        if k == SK.IntegerLiteralExpression:
            return self._decimal(e, loc)
        if k == SK.IntegerVectorExpression:
            return self._vector(e, loc)
        if k == SK.UnbasedUnsizedLiteralExpression:
            t = e.literal.rawText
            if t not in ("'0", "'1"):
                raise unsupported(loc, 'literal ' + t)
            return ir.Fill(loc, int(t[1]))
        if k in _UNARY:
            return ir.Unary(loc, _UNARY[k], self._expr(e.operand))
        if k in _BINARY:
            return ir.Binary(loc, _BINARY[k], self._expr(e.left), self._expr(e.right))
        if k == SK.ConditionalExpression:
            conds = _items(e.predicate.conditions)
            if len(conds) != 1 or conds[0].matchesClause is not None:
                raise unsupported(loc, 'conditional predicate ' + _text(e.predicate))
            return ir.Cond(loc, self._expr(conds[0].expr), self._expr(e.left), self._expr(e.right))
        if k == SK.ConcatenationExpression:
            parts = [self._expr(x) for x in _items(e.expressions)]
            if not parts:
                raise unsupported(loc, 'empty concatenation')
            return ir.Concat(loc, tuple(parts))
        if k == SK.MultipleConcatenationExpression:
            inner = _items(e.concatenation.expressions)
            x = self._expr(inner[0]) if len(inner) == 1 else ir.Concat(
                self._loc(e.concatenation), tuple(self._expr(y) for y in inner))
            return ir.Repl(loc, self._expr(e.expression), x)
        if k == SK.IdentifierSelectName:
            sels = _items(e.selectors)
            name = e.identifier.valueText
            if len(sels) != 1:
                raise unsupported(loc, 'select ' + _text(e))
            sel = sels[0].selector
            if sel is None:
                raise unsupported(loc, 'select ' + _text(e))
            if sel.kind == SK.BitSelect:
                return ir.BitSel(loc, name, self._expr(sel.expr))
            if sel.kind == SK.SimpleRangeSelect:
                return ir.PartSel(loc, name, self._expr(sel.left), self._expr(sel.right))
            raise unsupported(loc, 'select ' + _text(e))
        if k == SK.CastExpression:
            target = e.left
            if target.kind in _INTEGRAL:
                return ir.Cast(loc, self._type(target), self._expr(e.right))
            raise unsupported(loc, 'cast ' + _text(e))
        if k == SK.SignedCastExpression:
            return ir.Cast(loc, e.signing.valueText, self._expr(e.inner))
        raise unsupported(loc, 'expression {} ({})'.format(_kind_name(e), _text(e)[:80]))

    def _decimal(self, e, loc):
        t = e.literal.rawText.replace('_', '')
        if not t.isdigit():
            raise unsupported(loc, 'literal ' + e.literal.rawText)
        v = int(t)
        if v >= 2 ** 31:
            raise unsupported(loc, 'unsized literal {} does not fit an int'.format(t))
        return ir.IntLit(loc, v, None, True, e.literal.rawText)

    def _vector(self, e, loc):
        size = e.size.rawText.replace('_', '') if _present(e.size) else ''
        base = e.base.rawText.lower()
        digits = e.value.rawText.replace('_', '').lower()
        raw = '{}{}{}'.format(size, e.base.rawText, e.value.rawText)
        signed = 's' in base
        radix = {'b': 2, 'o': 8, 'd': 10, 'h': 16}[base[-1]]
        if any(c in 'xz?' for c in digits):
            raise unsupported(loc, 'literal with unknown bits ' + raw)
        try:
            v = int(digits, radix)
        except ValueError:
            raise unsupported(loc, 'literal ' + raw)
        width = int(size) if size else None
        if width is not None and (width < 1 or v >= 2 ** width):
            raise unsupported(loc, 'literal {} does not fit its size'.format(raw))
        if width is None and v >= 2 ** 32:
            raise unsupported(loc, 'unsized literal {} does not fit 32 bits'.format(raw))
        return ir.IntLit(loc, v, width, signed, raw)
