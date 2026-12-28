# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""What each check and proof proves: the harness it runs on, built by the runner, never by hand,
and the same for every backend and every configuration.

A harness is a generated top module, which instantiates the DUT, the spec or both by name, and a
role table, which gives each property of the harness its role. The top declares the parameter
port list of the DUT as written in its source, also in a harness of the spec alone, and forwards
each parameter to the instances by name; its ports and signals take the types that the DUT
declares for the ports of the same name (a care mask, those of the output it masks). A spec
port that the DUT does not have has no type in the top, so no harness is built: `interface`
fails, and all other checks are skipped.

A harness is built from the declarations of the DUT and the spec alone, without elaborating
them, so a run builds its harnesses once, before any of its configurations (`gate`). With a
concrete binding (Yosys, Jasper), the backend sets the public parameters of the top to the values
of its configuration; a free binding (Lean) leaves them free.

The theorem of a harness is that, under the assumptions that remain, every
assertion that remains holds; or, for a cover, that some input satisfies them. A backend reads
the sources and the top, applies the roles in order, and proves the theorem.

The roles follow one rule. The assumptions in the spec, including those of the instances
inside it and of the specs bound to them (`bind`), are its domain. An RTL-as-spec DUT is its own
spec, so all of its assumptions are its domain. The properties of any other DUT play no part: it
must conform on the whole domain of its spec. A role selects the properties inside an instance:
those it states and those of the instances inside it; the instance '' is the whole top.

Each signal of a top starts with a prefix for its role, so names cannot clash: `in_` for the
inputs of the DUT, `out_` for its outputs, `dut_` and `spec_` for the outputs of the DUT and of
an executable spec, and `a_` and `b_` for the outputs of two copies of the spec. The
instances are `i_dut`, `i_spec`, and `i_a` and `i_b` for two copies of the spec.

A spec may give an output `o` of the DUT a care mask, its output `o_care`: it says which
bits of `o` are unmasked; without a mask, all of them are. Only the unmasked bits are checked,
and determined: the specs of two copies must agree on the mask, and on the unmasked bits.

Sequential designs run with the framework's reset rule (`clocking`): every register starts
with an arbitrary value, and reset is asserted in cycle 0 and free from cycle 1. Every
assertion is checked in every cycle, from cycle 0.
"""

import dataclasses
import re
from pathlib import Path

from .frontend import CARE, cares

# The harness whose result decides each obligation.
OBLIGATIONS = {
    'spec.domain_determinism': 'domain_determinism',
    'spec.determinism': 'determinism',
    'spec.domain': 'domain',
    'spec.uniqueness': 'uniqueness',
    'conformance': 'conformance',
}
_DECIDES = {name: ob for ob, name in OBLIGATIONS.items()}

# The detail of a domain that reads outputs of the DUT (`Harness.independent`).
DEPENDENT = 'an assumption of the spec depends on an output of the DUT'


class HarnessError(Exception):
    """The design has ports that a top module cannot represent."""


@dataclasses.dataclass(frozen=True)
class Role:
    """Turn the properties of `flavor` inside `instance` into assertions (`to_assert`), into
    assumptions (`to_assume`), or drop them (`remove`)."""
    action: str
    flavor: str
    instance: str


@dataclasses.dataclass
class Harness:
    """One check or proof, and what its result means."""
    name: str        # names the harness in the results; its top module is pf_<name>
    comment: str     # what the top module holds, for its first line
    packages: list   # names of the packages that the top imports
    params: list     # source.Param of the parameter port list of the top, as the DUT declares it
    ports: list      # (name, type) of each port of the top, all of them inputs
    body: list       # lines of the top
    asserts: int     # how many assertions the top states itself
    instances: dict  # {instance: 'dut' or 'spec', what it instantiates}
    roles: list      # Role of each change, applied in order
    proven: str      # the theorem, if every assertion that remains is proven (or its cover met)
    failed: str      # what a refuted assertion shows
    cover: bool = False   # it proves the cover of the top, not the assertions that remain
    independent: tuple = ()  # (instance, prefix): its assumptions read no signal of the top
                             # that starts with prefix
    path: Path = None     # the file that holds its top module, once written

    @property
    def obligation(self):
        """The obligation that the harness decides."""
        return _DECIDES[self.name]

    def top(self, cfg=None):
        """The SystemVerilog source of the top module `pf_<name>`. Its parameters have the
        defaults that the DUT declares, or, with `cfg`, the values of that configuration."""
        cfg = cfg or {}
        imports = ''
        if self.packages:
            imports = ' import {};'.format(', '.join(p + '::*' for p in self.packages))
        head = 'module pf_{}{} ('.format(self.name, imports)
        if self.params:
            head = 'module pf_{}{} #(\n{}\n) ('.format(self.name, imports, ',\n'.join(
                '  ' + p.declaration(cfg.get(p.name)) for p in self.params))
        ports = ',\n'.join('  input {} {}'.format(t, n) for n, t in self.ports)
        return '\n'.join(['// Generated by pulp-formal. ' + self.comment, head, ports, ');'] +
                         self.body + ['endmodule', ''])


def build(scope, decls, packages, name):
    """The harness `name` of the IP of `scope`, from the declarations `decls` of its DUT and
    spec, {module: source.Module}, and the names `packages` of the packages in its sources."""
    return getattr(_Builder(scope, decls, packages), name)()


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
    """Inputs and outputs of `ports`, {name: (direction, type)}, as sorted lists of (name,
    type)."""
    odd = sorted(n for n in ports if not _IDENT.match(n))
    if odd:
        raise HarnessError('port names that are not plain identifiers: {}'.format(odd))
    other = sorted(n for n, (d, _) in ports.items() if d not in ('input', 'output'))
    if other:
        raise HarnessError('ports that are neither inputs nor outputs: {}'.format(other))
    ins = sorted((n, w) for n, (d, w) in ports.items() if d == 'input')
    outs = sorted((n, w) for n, (d, w) in ports.items() if d == 'output')
    if need_outputs and not outs:
        raise HarnessError('the DUT has no outputs')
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


def _wires(typed):
    """The declarations of the signals `typed`, [(name, type)]."""
    return ['  {} {};'.format(t, n) for n, t in typed]


class _Builder:
    """The harnesses of the IP of `scope` (see `build`). The checks of the spec read the ports of
    the spec alone; the proofs read those of the DUT, and count only if `interface` matches them."""

    def __init__(self, scope, decls, packages):
        self.packages = packages
        self.kind = scope['spec_kind']
        self.dut = scope['dut']
        self.spec = scope['spec']
        self.combinational = scope['fragment'] == 'combinational'
        dut_decls, spec_decls = decls[self.dut], decls[self.spec]
        # {name: (direction, declared type)}
        self.dut_ports, spec_ports = ({p.name: (p.direction, p.type) for p in d.ports}
                                      for d in (dut_decls, spec_decls))
        # The outputs of the DUT, which the inputs of a predicate spec of the same name read.
        self.dut_outputs = {n for n, (d, _) in self.dut_ports.items() if d == 'output'}
        self.spec_ins, self.spec_outs = split_ports(spec_ports, need_outputs=False)
        # {output of the DUT: its care mask}, for those that the spec has.
        self.cares = cares(self.dut_ports, spec_ports, self.kind)
        self.dut_types = dut_decls.port_types()
        # The parameters of the top, those of the DUT, and the ones it forwards.
        self.params = dut_decls.params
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
                raise HarnessError('the spec has a port {} that the DUT does not have'.format(n))
            out.append((prefix + n, self.dut_types[base]))
        return out

    def _unmasked(self, prefix, port):
        """The SystemVerilog expression for the output `port` of a spec with its masked
        bits zeroed. `prefix` says which instance of the spec to read it from, e.g. `spec_`
        for the spec, or `a_` and `b_` for two copies of it: the output is the signal
        `prefix + port`, and the mask is the signal `prefix + <care mask>`. An output without
        a care mask is returned as is."""
        if port in self.cares:
            return '({0}{1} & {0}{2})'.format(prefix, port, self.cares[port])
        return prefix + port

    def _harness(self, name, comment, ports, body, asserts, roles, instances, proven, failed,
                 **kw):
        """The Harness `name`, whose top has the packages and the parameters of every top."""
        return Harness(name, comment, self.packages, self.params, ports, body, asserts,
                       instances, roles, proven, failed, **kw)

    # Checks of the spec, on its own ports ---------------------------------------------------

    def _sig(self, port):
        """The top-level signal of an input of the spec: `out_` for an input of a property
        spec that reads an output of the DUT, `in_` for any other."""
        if self.kind == 'predicate' and port in self.dut_outputs:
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

    def domain_determinism(self):
        """The domain does not depend on undefined bits, nor, in a sequential spec, on its
        initial state: if the domain of copy a holds, so does that of copy b, on the same
        inputs, in every cycle."""
        sequential = '' if self.combinational else ' or on its initial state'
        return self._harness(
            'domain_determinism', 'Two copies of the spec on the same inputs.',
            self._spec_inputs(), self._two_copies(), 0, [
                Role('remove', 'assert', ''),
                Role('to_assert', 'assume', 'i_b')], {'i_a': 'spec', 'i_b': 'spec'},
            'the domain of the spec does not depend on undefined bits' + sequential,
            'the domain of the spec depends on undefined bits' + sequential)

    def determinism(self):
        """Within the domain, what the spec says does not depend on undefined bits, nor, in a
        sequential spec, on its initial state: two copies on the same inputs in the domain of
        both agree on the unmasked bits of every output, in every cycle. The assertions of a
        predicate spec say which outputs of the DUT are correct, so the copies must agree on them
        too. Those of any other spec are left out: assuming them would hide the inputs on which
        they fail. Whether the domain itself depends on undefined bits is
        `domain_determinism`."""
        body = self._two_copies()
        if self.spec_outs:
            body.append('  always_comb pf_outputs_equal: assert ({{{}}} == {{{}}});'.format(
                ', '.join(self._unmasked('a_', n) for n, _ in self.spec_outs),
                ', '.join(self._unmasked('b_', n) for n, _ in self.spec_outs)))
        sequential = '' if self.combinational else ' or on its initial state'
        predicate = self.kind == 'predicate'
        says = 'assertions and care masks' if predicate else 'outputs'
        return self._harness(
            'determinism', 'Two copies of the spec on the same inputs.',
            self._spec_inputs(), body, 1 if self.spec_outs else 0,
            [Role('to_assume', 'assert', 'i_a')] if predicate else
            [Role('remove', 'assert', 'i_a'), Role('remove', 'assert', 'i_b')],
            {'i_a': 'spec', 'i_b': 'spec'},
            'within the domain, the {} of the spec do not depend on undefined bits'.format(
                says) + sequential,
            'some of the {} of the spec are undefined for some input in its domain'.format(says) +
            ('' if self.combinational else ', or depend on the initial state'))

    def domain(self):
        """Some input is in the domain: a cover of the assumptions of the spec, in cycle 0
        for a sequential spec, when reset is asserted. The assumptions of a
        predicate spec must not read the outputs of the DUT, which would make them constrain
        the DUT instead of its inputs."""
        predicate = self.kind == 'predicate'
        return self._harness(
            'domain', 'The spec on free inputs.', self._spec_inputs(),
            _wires(self._spec_typed(self.spec_outs, 'a_')) + [
                self._spec_copy('i_spec', 'a_'),
                "  always_comb pf_domain_not_empty: cover (1'b1);"],
            0, [Role('remove', 'assert', '')], {'i_spec': 'spec'},
            'some input satisfies the assumptions of the spec' +
            (', which depend on inputs of the DUT only' if predicate else ''),
            'no input satisfies the assumptions of the spec: its domain is empty',
            cover=True, independent=('i_spec', 'out_') if predicate else ())

    def uniqueness(self):
        """A predicate spec allows at most one output for each input in the domain: its
        assertions become assumptions on two sets of outputs, which must then be equal, on
        the unmasked bits. The two copies must agree on the masks too, so that a mask may read
        the outputs."""
        ins, outs = split_ports(self.dut_ports)
        masks = sorted(self.cares.values())

        def cat(p):
            return '{' + ', '.join([self._unmasked(p, n) for n, _ in outs] +
                                   [p + c for c in masks]) + '}'

        def copy(name, p):
            return _instance(self.spec, self.spec_params, name,
                             [(n, 'in_' + n) for n, _ in ins] + [(n, p + n) for n, _ in outs] +
                             [(c, p + c) for c in masks])
        mask_wires = [(c, w) for c, w in self.spec_outs if c in masks]
        return self._harness(
            'uniqueness', 'At most one output satisfies the spec for each input.',
            self._dut_typed(ins, 'in_') +
            [x for p in ('a_', 'b_') for x in self._dut_typed(outs, p)],
            _wires(self._dut_typed(mask_wires, 'a_')) +
            _wires(self._dut_typed(mask_wires, 'b_')) +
            [copy('i_a', 'a_'), copy('i_b', 'b_'),
             '  always_comb pf_unique: assert ({} == {});'.format(cat('a_'), cat('b_'))],
            1, [
                Role('to_assume', 'assert', 'i_a'),
                Role('to_assume', 'assert', 'i_b')], {'i_a': 'spec', 'i_b': 'spec'},
            'at most one output satisfies the spec for every input in the domain',
            'counterexample found: two different outputs satisfy the spec for the same input')

    # Proofs --------------------------------------------------------------------------------

    def conformance(self):
        """The DUT equals an executable spec on the unmasked bits of every output,
        or satisfies every assertion of a predicate spec, for every input in the domain, in
        every cycle."""
        ins, outs = split_ports(self.dut_ports)
        predicate = self.kind == 'predicate'
        # A predicate spec reads the outputs of the DUT, and its care masks are left open.
        masks = [] if predicate else [
            (c, w) for c, w in self.spec_outs if c in self.cares.values()]
        conns = [(n, 'in_' + n) for n, _ in ins]
        body = _wires(self._dut_typed(outs, 'dut_')) + (
            [] if predicate else _wires(self._dut_typed(outs + masks, 'spec_'))) + [
            _instance(self.dut, self.dut_params, 'i_dut',
                      conns + [(n, 'dut_' + n) for n, _ in outs]),
            _instance(self.spec, self.spec_params, 'i_spec',
                      conns + [(n, ('dut_' if predicate else 'spec_') + n) for n, _ in outs] +
                      [(c, 'spec_' + c) for c, _ in masks])]
        if not predicate:
            for n, _ in outs:
                mask = self.cares.get(n)
                body.append('  always_comb pf_equal_{0}: assert ({1} == {2});'.format(
                    n, '(dut_{} & spec_{})'.format(n, mask) if mask else 'dut_' + n,
                    self._unmasked('spec_', n)))
        roles = [
            # The DUT must conform on the whole domain of the spec, whatever its own properties.
            Role('remove', 'assert', 'i_dut'),
            Role('remove', 'assume', 'i_dut')]
        if predicate:
            texts = ('the spec holds for the outputs of the DUT on every input in the domain',
                     'counterexample found: the spec does not hold for the outputs of the DUT')
        else:
            texts = ('DUT equals spec on all outputs for all inputs in the domain' +
                     (', on their unmasked bits' if self.cares else ''),
                     'counterexample found')
        return self._harness('conformance', 'The DUT and its spec.',
                             self._dut_typed(ins, 'in_'), body, 0 if predicate else len(outs),
                             roles, {'i_dut': 'dut', 'i_spec': 'spec'}, *texts)
