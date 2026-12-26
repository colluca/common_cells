# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""What each check and proof proves: the model it runs on, built by the runner, never by hand,
and the same for every backend.

A model is a generated top module, which instantiates the DUT, the spec or both by name, and a
role table, which gives each property of the model its role. The top declares the parameter
port list of the DUT as written in its source, also in a model of the spec alone, and forwards
each parameter to the instances by name; its ports and signals take the types that the DUT
declares for the ports of the same name (a care mask, those of the output it masks). A spec
port that the DUT does not have, or that is not as wide, has no type in the top, so no model is
built: `interface` fails, and all other checks are skipped.

A model is thus written once for every binding of the parameters: a concrete binding (Yosys,
Jasper) sets the defaults of the public parameters to the values of its configuration, and
nothing else; a free binding (Lean) leaves the parameters free.

The theorem of a model is that, under the assumptions that remain, every
assertion that remains holds; or, for a cover, that some input satisfies them. A backend reads
the sources and the top, applies the roles in order, and proves the theorem.

The roles follow one rule. The assumptions in the spec, including those of the instances
inside it, are the domain. The assumptions of a DUT that is not its own spec are requirements
on the design around them, so they become assertions. An RTL-as-spec DUT is its own spec, so
all of its assumptions are its domain. A role selects
the properties inside an instance: those it states and those of the instances inside it; the
instance '' is the whole top.

Each signal of a top starts with a prefix for its role, so names cannot clash: `in_` for the
inputs of the DUT, `out_` for its outputs, `dut_` and `spec_` for the outputs of the DUT and of
an executable spec, and `a_` and `b_` for the outputs of two copies of the spec. The
instances are `i_dut`, `i_spec`, and `i_a` and `i_b` for two copies of the spec.

A spec may give an output `o` of the DUT a care mask, its output `o_care`: the bits of `o`
that are cared; without a mask, all of them. Only the bits that are cared are checked, and
determined: the specs of two copies must agree on the mask, and on the bits it cares.

Sequential designs run with the framework's reset rule (`clocking`): every register starts
with an arbitrary value, and reset is asserted in cycle 0 and free from cycle 1. Every
assertion is checked in every cycle, from cycle 0.
"""

import dataclasses
import re

from .backends import FREE
from .frontend import CARE, cares
from .source import Property

# The model whose result decides each obligation.
OBLIGATIONS = {
    'spec.domain_determinism': 'domain_determinism',
    'spec.determinism': 'determinism',
    'spec.domain': 'domain',
    'spec.uniqueness': 'uniqueness',
    'conformance': 'conformance',
    'composition': 'composition',
}

# The detail of a domain that reads outputs of the DUT (`Model.independent`).
DEPENDENT = 'an assumption of the spec depends on an output of the DUT'


class ModelError(Exception):
    """The design has ports that a top module cannot represent, or nothing to prove."""


@dataclasses.dataclass(frozen=True)
class Role:
    """Turn the properties of `flavor` inside `instance` into assertions (`to_assert`), into
    assumptions (`to_assume`), or drop them (`remove`)."""
    action: str
    flavor: str
    instance: str


@dataclasses.dataclass
class Model:
    """One check or proof, and what its result means."""
    name: str        # names the model in the results; its top module is pf_<name>
    top: str         # SystemVerilog source of the top module
    roles: list      # Role of each change, applied in order
    targets: list    # Property of each assertion it proves (or of its cover)
    proven: str      # the theorem, if every target is proven (or covered)
    failed: str      # what a refuted target shows
    cover: bool = False   # the target is the cover of the top, not the remaining assertions
    strip: str = ''       # prefix of the property names that results leave out
    independent: tuple = ()  # (instance, prefix): its assumptions read no signal of the top
                             # that starts with prefix


def build(job, design, name):
    """The model `name` of `job`, on `design` (frontend.Design): with the parameter values of
    the configuration of `job`, or with free parameters if its binding is FREE."""
    return getattr(_Builder(job, design), name)()


def clocking(job):
    """(clock, reset, asserted value) of the top modules of a sequential IP, or None."""
    if job.scope['fragment'] == 'combinational':
        return None
    reset = job.scope['reset']
    return ('in_' + job.scope['clock'], 'in_' + reset['port'],
            1 if reset['active'] == 'high' else 0)


# Ports ------------------------------------------------------------------------------------

_IDENT = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*$')


def split_ports(ports, need_outputs=True):
    """Inputs and outputs of a design, as sorted lists of (name, width)."""
    odd = sorted(n for n in ports if not _IDENT.match(n))
    if odd:
        raise ModelError('port names that are not plain identifiers: {}'.format(odd))
    other = sorted(n for n, (d, _) in ports.items() if d not in ('input', 'output'))
    if other:
        raise ModelError('ports that are neither inputs nor outputs: {}'.format(other))
    ins = sorted((n, w) for n, (d, w) in ports.items() if d == 'input')
    outs = sorted((n, w) for n, (d, w) in ports.items() if d == 'output')
    if need_outputs and not outs:
        raise ModelError('the DUT has no outputs')
    return ins, outs


# Top modules ------------------------------------------------------------------------------

def _forward(params):
    """The parameter value assignment that forwards the parameters `params` by name."""
    if not params:
        return ''
    return '#({}) '.format(', '.join('.{0}({0})'.format(p) for p in params))


def _instance(module, params, name, conns):
    return '  {} {}{} ({});'.format(module, _forward(params), name, ', '.join(
        '.{}({})'.format(port, sig) for port, sig in conns))


def _module(name, packages, header, params, ports, body):
    """The top module `pf_<name>`: its parameter port list `params` (declarations), and
    `ports`, inputs of the declared types [(name, type)]."""
    imports = ' import {};'.format(', '.join(p + '::*' for p in packages)) if packages else ''
    decls = ',\n'.join('  input {} {}'.format(t, n) for n, t in ports)
    head = 'module pf_{}{} ('.format(name, imports)
    if params:
        head = 'module pf_{}{} #(\n{}\n) ('.format(name, imports, ',\n'.join(
            '  ' + p for p in params))
    return '\n'.join(['// Generated by pulp-formal. ' + header, head, decls, ');'] + body +
                     ['endmodule', ''])


def _wires(typed):
    """The declarations of the signals `typed`, [(name, type)]."""
    return ['  {} {};'.format(t, n) for n, t in typed]


def header(decls, cfg, binding):
    """The parameter port list of a top that declares the parameters of the module `decls`
    (source.Module): its declarations, with the defaults of the public parameters set to
    the values of the configuration `cfg` in a concrete binding."""
    if binding == FREE:
        return [p.declaration() for p in decls.params]
    public = set(decls.public_params())
    unknown = sorted(set(cfg) - public)
    if unknown:
        raise ModelError('the scope sets {}, which {} does not declare as parameters'.format(
            unknown, decls.name))
    return [p.declaration(cfg[p.name] if p.public and p.name in cfg else None)
            for p in decls.params]


# The Property of an assertion, or of a cover, that a top module states.
_ASSERT = Property('assert', False, 'AlwaysComb')
_COVER = Property('cover', False, 'AlwaysComb')


# The properties the roles leave as targets -----------------------------------------------

def _targets(roles, instances, top):
    """The properties that remain assertions once `roles` are applied: those of each
    instance, {name: Property list of its design}, and `top`, those of the top itself."""
    props = [['', p.flavor, p] for p in top]
    props += [[inst, p.flavor, p] for inst, ps in instances.items() for p in ps]

    def selected(entry, role):
        inst, flavor, _ = entry
        return flavor == role.flavor and role.instance in ('', inst)

    for role in roles:
        if role.action == 'remove':
            props = [e for e in props if not selected(e, role)]
            continue
        for e in props:
            if selected(e, role):
                e[1] = 'assert' if role.action == 'to_assert' else 'assume'
    return [p for _, flavor, p in props if flavor == 'assert']


class _Builder:
    """The models of one configuration of `job`, on `design`. The checks of the spec read the
    ports of the spec alone; the proofs read those of the DUT, which the interface check has
    matched to them."""

    def __init__(self, job, design):
        self.design = design
        self.kind = job.scope['spec_kind']
        self.cfg = job.cfg
        self.binding = job.binding
        self.dut = job.scope['dut']
        self.spec = job.scope['spec']
        self.combinational = job.scope['fragment'] == 'combinational'
        # The outputs of the DUT, which the inputs of a property spec of the same name read.
        self.dut_outputs = {n for n, (d, _) in design.dut.ports.items() if d == 'output'}
        self.spec_ins, self.spec_outs = split_ports(design.spec.ports, need_outputs=False)
        # {output of the DUT: its care mask}, for those that the spec has.
        self.cares = cares(design.dut.ports, design.spec.ports, self.kind)
        # The declarations of the DUT and of the spec, and the parameters a top forwards.
        dut_decls, spec_decls = design.decls[self.dut], design.decls[self.spec]
        for who, decls, side in (('DUT', dut_decls, design.dut), ('spec', spec_decls,
                                                                design.spec)):
            declared = {p.name: p.direction for p in decls.ports}
            elaborated = {n: d for n, (d, _) in side.ports.items()}
            if declared != elaborated:
                raise ModelError('the ports the {} declares, {}, differ from those elaborated, '
                                 '{}'.format(who, declared, elaborated))
        self.dut_types = dut_decls.port_types()
        self.dut_header = header(dut_decls, self.cfg, self.binding)
        self.dut_params = dut_decls.public_params()
        # The spec gets the parameters of the top that it declares.
        self.spec_params = [p for p in spec_decls.public_params() if p in self.dut_params]

    def _dut_typed(self, ports, prefix=''):
        """[(prefix + name, declared type)] of ports of the DUT; a care mask takes the type of
        the output it masks."""
        return [(prefix + n, self.dut_types[n] if n in self.dut_types else
                 self.dut_types[n[:-len(CARE)]]) for n, _ in ports]

    def _spec_typed(self, ports, prefix=''):
        """[(prefix + name, type)] of ports of the spec, with the types the DUT declares for the
        ports of the same name: the spec's own declarations may read what a top cannot (e.g.
        a function declared in the spec's body)."""
        out = []
        for n, _ in ports:
            base = n if n in self.dut_types else n[:-len(CARE)] if n.endswith(CARE) else None
            if base not in self.dut_types:
                raise ModelError('the spec has a port {} that the DUT does not have'.format(n))
            if self.design.spec.ports[n][1] != self.design.dut.ports[base][1]:
                raise ModelError('the spec port {} ({}) is not as wide as the DUT port {} '
                                 '({})'.format(n, self.design.spec.ports[n][1], base,
                                               self.design.dut.ports[base][1]))
            out.append((prefix + n, self.dut_types[base]))
        return out

    def _cared(self, prefix, port):
        """The SystemVerilog expression for the output `port` of a spec with its don't-care
        bits zeroed. `prefix` says which instance of the spec to read it from, e.g. `spec_`
        for the spec, or `a_` and `b_` for two copies of it: the output is the signal
        `prefix + port`, and the mask is the signal `prefix + <care mask>`. An output without
        a care mask is returned as is."""
        if port in self.cares:
            return '({0}{1} & {0}{2})'.format(prefix, port, self.cares[port])
        return prefix + port

    def _model(self, name, header, ports, body, top, roles, instances, proven, failed, **kw):
        """The Model `name`: its top module, of `ports` and `body`, which states the
        properties `top`, and its roles, on the instances {name: Property list}."""
        source = _module(name, self.design.packages, header, self.dut_header, ports, body)
        targets = top if kw.get('cover') else _targets(roles, instances, top)
        return Model(name, source, roles, targets, proven, failed, **kw)

    # Checks of the spec, on its own ports ---------------------------------------------------

    def _sig(self, port):
        """The top-level signal of an input of the spec: `out_` for an input of a property
        spec that reads an output of the DUT, `in_` for any other."""
        if self.kind == 'properties' and port in self.dut_outputs:
            return 'out_' + port
        return 'in_' + port

    def _spec_inputs(self):
        return [(self._sig(n), t) for n, t in self._spec_typed(self.spec_ins)]

    def _spec_copy(self, name, outputs):
        """A copy of the spec on the shared inputs, with its outputs on `outputs` + name."""
        return _instance(self.spec, self.spec_params, name,
                         [(n, self._sig(n)) for n, _ in self.spec_ins] +
                         [(n, outputs + n) for n, _ in self.spec_outs])

    def _two_copies(self):
        return (_wires(self._spec_typed(self.spec_outs, 'a_')) +
                _wires(self._spec_typed(self.spec_outs, 'b_')) +
                [self._spec_copy('i_a', 'a_'), self._spec_copy('i_b', 'b_')])

    def _copies(self, *names):
        return {n: self.design.spec.properties for n in names}

    def domain_determinism(self):
        """The domain does not depend on undefined bits, nor, in a sequential spec, on its
        initial state: if the domain of copy a holds, so does that of copy b, on the same
        inputs, in every cycle."""
        sequential = '' if self.combinational else ' or on its initial state'
        return self._model(
            'domain_determinism', 'Two copies of the spec on the same inputs.',
            self._spec_inputs(), self._two_copies(), [], [
                Role('remove', 'assert', ''),
                Role('to_assert', 'assume', 'i_b')], self._copies('i_a', 'i_b'),
            'the domain of the spec does not depend on undefined bits' + sequential,
            'the domain of the spec depends on undefined bits' + sequential)

    def determinism(self):
        """Within the domain, the outputs and properties of the spec do not depend on
        undefined bits, nor, in a sequential spec, on its initial state: two copies on the
        same inputs in the domain of both agree on every output, on the bits it cares if it
        has a care mask, and every property, in every cycle. Whether the domain itself
        depends on them is `domain_determinism`."""
        body, top = self._two_copies(), []
        if self.spec_outs:
            body.append('  always_comb pf_outputs_equal: assert ({{{}}} == {{{}}});'.format(
                ', '.join(self._cared('a_', n) for n, _ in self.spec_outs),
                ', '.join(self._cared('b_', n) for n, _ in self.spec_outs)))
            top.append(_ASSERT)
        sequential = '' if self.combinational else ' or on its initial state'
        return self._model(
            'determinism', 'Two copies of the spec on the same inputs.',
            self._spec_inputs(), body, top, [
                Role('to_assume', 'assert', 'i_a')], self._copies('i_a', 'i_b'),
            'within the domain, the outputs and properties of the spec do not depend on '
            'undefined bits' + sequential,
            'some output or property of the spec is undefined for some input in its domain' +
            ('' if self.combinational else ', or depends on the initial state'))

    def domain(self):
        """Some input is in the domain: a cover of the assumptions of the spec, in cycle 0
        for a sequential spec, when reset is asserted. The assumptions of a
        property spec must not read the outputs of the DUT, which would make them constrain
        the DUT instead of its inputs."""
        props = self.kind == 'properties'
        return self._model(
            'domain', 'The spec on free inputs.', self._spec_inputs(),
            _wires(self._spec_typed(self.spec_outs, 'a_')) + [
                self._spec_copy('i_spec', 'a_'),
                "  always_comb pf_domain_not_empty: cover (1'b1);"],
            [_COVER], [Role('remove', 'assert', '')], self._copies('i_spec'),
            'some input satisfies the assumptions of the spec' +
            (', which depend on inputs of the DUT only' if props else ''),
            'no input satisfies the assumptions of the spec: its domain is empty',
            cover=True, independent=('i_spec', 'out_') if props else ())

    def uniqueness(self):
        """A property spec allows at most one output for each input in the domain: its
        assertions become assumptions on two sets of outputs, which must then be equal, on
        the bits that the care masks of the spec care. The two copies must agree on the
        masks too, so that a mask may read the outputs."""
        ins, outs = split_ports(self.design.ports)
        masks = sorted(self.cares.values())

        def cat(p):
            return '{' + ', '.join([self._cared(p, n) for n, _ in outs] +
                                   [p + c for c in masks]) + '}'

        def copy(name, p):
            return _instance(self.spec, self.spec_params, name,
                             [(n, 'in_' + n) for n, _ in ins] + [(n, p + n) for n, _ in outs] +
                             [(c, p + c) for c in masks])
        mask_wires = [(c, w) for c, w in self.spec_outs if c in masks]
        return self._model(
            'uniqueness', 'At most one output satisfies the spec for each input.',
            self._dut_typed(ins, 'in_') +
            [x for p in ('a_', 'b_') for x in self._dut_typed(outs, p)],
            _wires(self._dut_typed(mask_wires, 'a_')) +
            _wires(self._dut_typed(mask_wires, 'b_')) +
            [copy('i_a', 'a_'), copy('i_b', 'b_'),
             '  always_comb pf_unique: assert ({} == {});'.format(cat('a_'), cat('b_'))],
            [_ASSERT], [
                Role('to_assume', 'assert', 'i_a'),
                Role('to_assume', 'assert', 'i_b')], self._copies('i_a', 'i_b'),
            'at most one output satisfies the spec for every input in the domain',
            'counterexample found: two different outputs satisfy the spec for the same input')

    # Proofs --------------------------------------------------------------------------------

    def _pair(self, outputs):
        """The DUT and the spec on the same inputs; the outputs of the DUT on `dut_`, those of
        an executable spec, and its care masks, on `outputs`. A property spec reads the
        outputs of the DUT, and its care masks are left open."""
        ins, outs = split_ports(self.design.ports)
        props = self.kind == 'properties'
        conns = [(n, 'in_' + n) for n, _ in ins]
        masks = [] if props else [(c, w) for c, w in self.spec_outs if c in self.cares.values()]
        body = _wires(self._dut_typed(outs, 'dut_')) + (
            [] if props else _wires(self._dut_typed(outs + masks, outputs)))
        return ins, outs, body + [
            _instance(self.dut, self.dut_params, 'i_dut',
                      conns + [(n, 'dut_' + n) for n, _ in outs]),
            _instance(self.spec, self.spec_params, 'i_spec',
                      conns + [(n, ('dut_' if props else outputs) + n) for n, _ in outs] +
                      [(c, outputs + c) for c, _ in masks])]

    def _pair_instances(self):
        return {'i_dut': self.design.dut.properties, 'i_spec': self.design.spec.properties}

    def conformance(self):
        """The DUT equals an executable spec on every output, on the bits it cares if it has
        a care mask, or satisfies every assertion of a property spec, for every input in the
        domain, in every cycle."""
        props = self.kind == 'properties'
        if props and not any(p.flavor == 'assert' for p in self.design.spec.properties):
            raise ModelError('the spec states no assertion')
        ins, outs, body = self._pair('spec_')
        top = []
        if not props:
            for n, _ in outs:
                mask = self.cares.get(n)
                body.append('  always_comb pf_equal_{0}: assert ({1} == {2});'.format(
                    n, '(dut_{} & spec_{})'.format(n, mask) if mask else 'dut_' + n,
                    self._cared('spec_', n)))
                top.append(_ASSERT)
        roles = [
            # The DUT behaves as without its properties, which composition proves.
            Role('remove', 'assert', 'i_dut'),
            Role('remove', 'assume', 'i_dut')]
        if props:
            texts = ('the spec holds for the outputs of the DUT on every input in the domain',
                     'counterexample found: the spec does not hold for the outputs of the DUT')
        else:
            texts = ('DUT equals spec on all outputs for all inputs in the domain' +
                     (', on the bits that their care masks care' if self.cares else ''),
                     'counterexample found')
        return self._model('conformance', 'The DUT and its spec.',
                           self._dut_typed(ins, 'in_'), body, top, roles,
                           self._pair_instances(), *texts)

    def composition(self):
        """On every input in the domain, every property inside the DUT holds: every assertion
        there, and, unless the DUT is its own spec, every assumption, of its RTL, of the
        submodules inside it and of the specs bound to them. The domain is that of the spec,
        or, for an RTL-as-spec DUT, all of its assumptions."""
        texts = ('every property inside the DUT holds on every input in the domain',
                 'counterexample found: a property inside the DUT does not hold')
        if self.kind == 'rtl':
            ins, outs = split_ports(self.design.ports)
            # The DUT is the design proven, so its properties are named from it.
            return self._model(
                'composition', 'The DUT.', self._dut_typed(ins, 'in_'),
                _wires(self._dut_typed(outs, 'dut_')) + [_instance(
                    self.dut, self.dut_params, 'i_dut',
                                                  [(n, 'in_' + n) for n, _ in ins] +
                                                  [(n, 'dut_' + n) for n, _ in outs])],
                [], [], {'i_dut': self.design.dut.properties}, *texts, strip='i_dut.')
        ins, outs, body = self._pair('spec_')
        return self._model(
            'composition', 'The DUT and its spec.', self._dut_typed(ins, 'in_'), body,
            [], [
                # The DUT is not its own spec: all of its assumptions become assertions. The
                # spec only brings its domain.
                Role('to_assert', 'assume', 'i_dut'),
                Role('remove', 'assert', 'i_spec')],
            self._pair_instances(), *texts)
