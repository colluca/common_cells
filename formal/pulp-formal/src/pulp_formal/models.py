# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""What each check and proof proves: the model it runs on, built by the runner, never by hand,
and the same for every backend.

A model is a generated top module, which instantiates the DUT, the spec or both by name, with
the parameter values of the configuration, and a role table, which gives each property of the
model its role. The theorem of a model is that, under the assumptions that remain, every
assertion that remains holds; or, for a cover, that some input satisfies them. A backend reads
the sources and the top, applies the roles in order, and proves the theorem.

The roles follow one rule. The assumptions of the spec module itself are the domain. Any
other assumption, of an instance inside the spec or the DUT, is a requirement on the design
around it, so it becomes an assertion: no internal domain is ever assumed. A role selects
properties by the instance that states them: `own` those it states itself, `inner` those of
the instances inside it, `all` both; the instance '' is the top.

Each signal of a top starts with a prefix for its role, so names cannot clash: `in_` for the
inputs of the DUT, `out_` for its outputs, `dut_` and `spec_` for the outputs of the DUT and of
an executable spec, and `a_` and `b_` for the outputs of two copies of the spec. The
instances are `i_dut`, `i_spec`, and `i_a` and `i_b` for two copies of the spec.

Sequential designs run with the framework's reset rule (`clocking`): every register starts
with an arbitrary value, and reset is asserted in cycle 0 and free from cycle 1. Every
assertion is checked in every cycle, from cycle 0.
"""

import dataclasses
import re

from .frontend import Property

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
    """Turn the properties of `flavor` that `instance` states (`which`: own, inner or all)
    into assertions (`to_assert`), into assumptions (`to_assume`), or drop them (`remove`)."""
    action: str
    flavor: str
    instance: str
    which: str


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
    binds: bool = False   # read with the bind statements of the specs of the DUT's submodules
    strip: str = ''       # prefix of the property names that results leave out
    independent: tuple = ()  # (instance, prefix): its own assumptions read no signal of the
                             # top that starts with prefix


def build(job, design, name):
    """The model `name` of the configuration of `job`, on `design` (frontend.Design)."""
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

def _params(cfg):
    if not cfg:
        return ''
    return '#({}) '.format(', '.join('.{}({})'.format(k, v) for k, v in cfg.items()))


def _instance(module, cfg, name, conns):
    return '  {} {}{} ({});'.format(module, _params(cfg), name, ', '.join(
        '.{}({})'.format(port, sig) for port, sig in conns))


def _module(name, packages, header, ports, body):
    imports = ' import {};'.format(', '.join(p + '::*' for p in packages)) if packages else ''
    decls = ',\n'.join('  input logic [{}:0] {}'.format(w - 1, n) for n, w in ports)
    return '\n'.join(['// Generated by pulp-formal. ' + header,
                      'module pf_{}{} ('.format(name, imports), decls, ');'] + body +
                     ['endmodule', ''])


def _wires(prefix, outs):
    return ['  logic [{}:0] {}{};'.format(w - 1, prefix, n) for n, w in outs]


# The Property of an assertion, or of a cover, that a top module states.
_ASSERT = Property('assert', False, 'AlwaysComb', True)
_COVER = Property('cover', False, 'AlwaysComb', True)


# The properties the roles leave as targets -----------------------------------------------

def _targets(roles, instances, top):
    """The properties that remain assertions once `roles` are applied: those of each
    instance, {name: Property list of its design}, and `top`, those of the top itself."""
    props = [['', p.flavor, p] for p in top]
    props += [[inst, p.flavor, p] for inst, ps in instances.items() for p in ps]

    def selected(entry, role):
        inst, flavor, p = entry
        if flavor != role.flavor:
            return False
        if role.instance == '':
            own = inst == ''
        elif inst == role.instance:
            own = p.own
        else:
            return False
        return role.which == 'all' or (role.which == 'own') == own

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
        self.dut = job.scope['dut']
        self.spec = job.scope['spec']
        self.combinational = job.scope['fragment'] == 'combinational'
        # The outputs of the DUT, which the inputs of a property spec of the same name read.
        self.dut_outputs = {n for n, (d, _) in design.dut.ports.items() if d == 'output'}
        self.spec_ins, self.spec_outs = split_ports(design.spec.ports, need_outputs=False)

    def _model(self, name, header, ports, body, top, roles, instances, proven, failed, **kw):
        """The Model `name`: its top module, of `ports` and `body`, which states the
        properties `top`, and its roles, on the instances {name: Property list}."""
        source = _module(name, self.design.packages, header, ports, body)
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
        return [(self._sig(n), w) for n, w in self.spec_ins]

    def _spec_copy(self, name, outputs):
        """A copy of the spec on the shared inputs, with its outputs on `outputs` + name."""
        return _instance(self.spec, self.cfg, name,
                         [(n, self._sig(n)) for n, _ in self.spec_ins] +
                         [(n, outputs + n) for n, _ in self.spec_outs])

    def _two_copies(self):
        return (_wires('a_', self.spec_outs) + _wires('b_', self.spec_outs) +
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
                Role('remove', 'assert', '', 'all'),
                Role('remove', 'assume', 'i_a', 'inner'),
                Role('remove', 'assume', 'i_b', 'inner'),
                Role('to_assert', 'assume', 'i_b', 'own')], self._copies('i_a', 'i_b'),
            'the domain of the spec does not depend on undefined bits' + sequential,
            'the domain of the spec depends on undefined bits' + sequential)

    def determinism(self):
        """Within the domain, the outputs and properties of the spec do not depend on
        undefined bits, nor, in a sequential spec, on its initial state: two copies on the
        same inputs in the domain of both agree on every output and property, in every
        cycle. Whether the domain itself depends on them is `domain_determinism`."""
        body, top = self._two_copies(), []
        if self.spec_outs:
            body.append('  always_comb pf_outputs_equal: assert ({{{}}} == {{{}}});'.format(
                ', '.join('a_' + n for n, _ in self.spec_outs),
                ', '.join('b_' + n for n, _ in self.spec_outs)))
            top.append(_ASSERT)
        sequential = '' if self.combinational else ' or on its initial state'
        return self._model(
            'determinism', 'Two copies of the spec on the same inputs.',
            self._spec_inputs(), body, top, [
                Role('to_assume', 'assert', 'i_a', 'all'),
                Role('to_assert', 'assume', 'i_b', 'inner')], self._copies('i_a', 'i_b'),
            'within the domain, the outputs and properties of the spec do not depend on '
            'undefined bits' + sequential,
            'some output or property of the spec is undefined for some input in its domain' +
            ('' if self.combinational else ', or depends on the initial state'))

    def domain(self):
        """Some input is in the domain: a cover of the assumptions of the spec module itself,
        in cycle 0 for a sequential spec, when reset is asserted. The assumptions of a
        property spec must not read the outputs of the DUT, which would make them constrain
        the DUT instead of its inputs."""
        props = self.kind == 'properties'
        return self._model(
            'domain', 'The spec on free inputs.', self._spec_inputs(),
            _wires('a_', self.spec_outs) + [
                self._spec_copy('i_spec', 'a_'),
                "  always_comb pf_domain_not_empty: cover (1'b1);"],
            [_COVER], [
                Role('remove', 'assert', '', 'all'),
                Role('remove', 'assume', 'i_spec', 'inner')], self._copies('i_spec'),
            'some input satisfies the assumptions of the spec' +
            (', which depend on inputs of the DUT only' if props else ''),
            'no input satisfies the assumptions of the spec: its domain is empty',
            cover=True, independent=('i_spec', 'out_') if props else ())

    def uniqueness(self):
        """A property spec allows at most one output for each input in the domain: its
        assertions become assumptions on two sets of outputs, which must then be equal."""
        ins, outs = split_ports(self.design.ports)

        def cat(p):
            return '{' + ', '.join(p + n for n, _ in outs) + '}'

        def copy(name, p):
            return _instance(self.spec, self.cfg, name,
                             [(n, 'in_' + n) for n, _ in ins] + [(n, p + n) for n, _ in outs])
        return self._model(
            'uniqueness', 'At most one output satisfies the spec for each input.',
            [('in_' + n, w) for n, w in ins] +
            [(p + n, w) for p in ('a_', 'b_') for n, w in outs],
            [copy('i_a', 'a_'), copy('i_b', 'b_'),
             '  always_comb pf_unique: assert ({} == {});'.format(cat('a_'), cat('b_'))],
            [_ASSERT], [
                Role('to_assume', 'assert', 'i_a', 'all'),
                Role('to_assume', 'assert', 'i_b', 'all')], self._copies('i_a', 'i_b'),
            'at most one output satisfies the spec for every input in the domain',
            'counterexample found: two different outputs satisfy the spec for the same input')

    # Proofs --------------------------------------------------------------------------------

    def _pair(self, outputs):
        """The DUT and the spec on the same inputs; the outputs of the DUT on `dut_`, those of
        an executable spec on `outputs`. A property spec reads the outputs of the DUT."""
        ins, outs = split_ports(self.design.ports)
        props = self.kind == 'properties'
        conns = [(n, 'in_' + n) for n, _ in ins]
        body = _wires('dut_', outs) + ([] if props else _wires(outputs, outs))
        return ins, outs, body + [
            _instance(self.dut, self.cfg, 'i_dut', conns + [(n, 'dut_' + n) for n, _ in outs]),
            _instance(self.spec, self.cfg, 'i_spec',
                      conns + [(n, ('dut_' if props else outputs) + n) for n, _ in outs])]

    def _pair_instances(self):
        return {'i_dut': self.design.dut.properties, 'i_spec': self.design.spec.properties}

    def conformance(self):
        """The DUT equals an executable spec on every output, or satisfies every assertion
        of a property spec, for every input in the domain, in every cycle."""
        props = self.kind == 'properties'
        if props and not any(p.flavor == 'assert' for p in self.design.spec.properties):
            raise ModelError('the spec states no assertion')
        ins, outs, body = self._pair('spec_')
        top = []
        if not props:
            for n, _ in outs:
                body.append('  always_comb pf_equal_{0}: assert (dut_{0} == spec_{0});'
                            .format(n))
                top.append(_ASSERT)
        roles = [
            # The DUT behaves as without its properties, which composition proves.
            Role('remove', 'assert', 'i_dut', 'all'),
            Role('remove', 'assume', 'i_dut', 'all'),
            Role('to_assert', 'assume', 'i_spec', 'inner')]
        if props:
            texts = ('the spec holds for the outputs of the DUT on every input in the domain',
                     'counterexample found: the spec does not hold for the outputs of the DUT')
        else:
            texts = ('DUT equals spec on all outputs for all inputs in the domain',
                     'counterexample found')
        return self._model('conformance', 'The DUT and its spec.',
                           [('in_' + n, w) for n, w in ins], body, top, roles,
                           self._pair_instances(), *texts, binds=True)

    def composition(self):
        """On every input in the domain, every property inside the DUT holds: the
        assumptions of the specs bound to its submodules, and of any submodule or RTL inside
        it, and every assertion there. The domain is that of the spec, or of the DUT if it is
        its own spec."""
        texts = ('every property inside the DUT holds on every input in the domain',
                 'counterexample found: a property inside the DUT does not hold')
        if self.kind == 'rtl':
            ins, outs = split_ports(self.design.ports)
            # The DUT is the design proven, so its properties are named from it.
            return self._model(
                'composition', 'The DUT.', [('in_' + n, w) for n, w in ins],
                _wires('dut_', outs) + [_instance(self.dut, self.cfg, 'i_dut',
                                                  [(n, 'in_' + n) for n, _ in ins] +
                                                  [(n, 'dut_' + n) for n, _ in outs])],
                [], [Role('to_assert', 'assume', 'i_dut', 'inner')],
                {'i_dut': self.design.dut.properties}, *texts, binds=True, strip='i_dut.')
        ins, outs, body = self._pair('spec_')
        return self._model(
            'composition', 'The DUT and its spec.', [('in_' + n, w) for n, w in ins], body,
            [], [
                # The DUT is not its own spec: all of its assumptions become assertions. The
                # spec only brings its domain.
                Role('to_assert', 'assume', 'i_dut', 'all'),
                Role('remove', 'assert', 'i_spec', 'all'),
                Role('remove', 'assume', 'i_spec', 'inner')],
            self._pair_instances(), *texts, binds=True)
