# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""What each proof proves: the model it runs on, built by the runner, never by hand.

A model is a Yosys script that builds a design to prove from the netlists saved by
`elaboration.py`, and the files the script reads. The runner wraps it in a SymbiYosys
configuration and runs it (`proofs.py`), the same way for every proof. Every model starts
from the same netlists as the checks: the DUT, with the specs of its submodules bound, and
the spec. A model only decides what their properties mean in its proof.

Where a property comes from decides what it means in a proof. The assumptions of the spec
module itself are the environment: the input domain, under which every proof runs. Any other
assumption, of an instance inside the spec or inside the DUT, is a requirement on the design
that instantiates it, so it becomes an assertion: no internal domain is ever assumed. The
netlists keep their hierarchy, which tells these apart, and are flattened once their
properties are converted. The conversions change the role of properties, never when or
under which condition they are checked.

The models of a property spec read a top module generated from the elaborated ports of the
DUT, never from the spec. It instantiates the elaborated DUT (`pf_dut`) and spec (`pf_spec`)
modules by name, so no parameter is passed twice. Each signal name starts with a prefix for
its role, so names cannot clash: `in_` for the inputs of the DUT, `out_` for its outputs, and
`a_` and `b_` for the two sets of output values of the uniqueness check.
"""

import dataclasses
import re
from pathlib import Path

from . import yosys

_IDENT = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*$')


@dataclasses.dataclass
class Model:
    """The model of one proof, and what its result means."""
    name: str          # names the run directory
    script: list       # Yosys commands that build the model
    files: list        # (name, text) of the generated files the script reads
    netlists: list     # paths of the saved netlists the script loads
    proven: str        # the theorem, if the proof passes
    failed: str        # what a counterexample shows


class HarnessError(Exception):
    """The DUT has ports that the generated top module cannot represent, or there is
    nothing to prove."""


# Designs --------------------------------------------------------------------------------

def _load(netlist, top, name):
    """Load the saved netlist `netlist`, whose top module is `top`, and rename it to
    `name`."""
    return ['read_rtlil {}'.format(Path(netlist).name), 'rename {} {}'.format(top, name)]


def _flatten(name):
    return ['hierarchy -top {}'.format(name), 'flatten']


def _inner_assumptions_to_assertions(name):
    """The assumptions of every module but `name`, the top, become assertions."""
    return ['chformal -assume -assume2assert * {} %d'.format(name)]


def _dut_without_properties(job, design):
    """The DUT, flattened, without the properties inside it, which composition proves. The
    specs bound to its submodules only read its signals, so it behaves as without them. Its
    undefined bits may take any value."""
    return (_load(design.dut_il, job.scope['dut'], 'pf_dut') + ['chformal -remove'] +
            _flatten('pf_dut') +
            ['setundef -undriven -anyseq pf_dut', 'design -stash pf_dut_design'])


def _spec(job, design, extra=()):
    """The spec, flattened, with the assumptions of the instances inside it as assertions,
    and the commands `extra` applied before flattening. Its undefined bits are 0: the spec
    was shown not to depend on them by spec.determinism."""
    return (_load(design.spec_il, job.scope['spec'], 'pf_spec') +
            _inner_assumptions_to_assertions('pf_spec') + list(extra) + _flatten('pf_spec') +
            ['setundef -undriven -zero pf_spec'])


def _with_dut(top):
    """Add the stashed DUT, and read the generated top module `top`. Its immediate assertion,
    if any, is read as a $check cell, which LOWER_PROPERTIES turns into an $assert cell, as
    it does with every property of the model."""
    return ['design -copy-from pf_dut_design -as pf_dut pf_dut',
            'read_verilog -formal {}'.format(top),
            'hierarchy -top pf_top', 'proc', 'flatten'] + yosys.LOWER_PROPERTIES


# Models ---------------------------------------------------------------------------------

def executable_conformance(job, design):
    """The DUT equals an executable spec on every output, for every input in the domain."""
    return Model(
        'conformance',
        _dut_without_properties(job, design) + _spec(job, design) + [
            'design -copy-from pf_dut_design -as pf_dut pf_dut',
            # Compares every output port; fails if the port lists differ.
            'miter -equiv -flatten -make_assert pf_spec pf_dut pf_miter',
            'hierarchy -top pf_miter'] + yosys.LOWER_PROPERTIES,
        [], [design.dut_il, design.spec_il],
        'DUT equals spec on all outputs for all inputs in the domain',
        'counterexample found')


def property_conformance(job, design):
    """Every assertion of a property spec holds for the outputs of the DUT, on every input
    in the domain."""
    if not any(p.flavor == 'assert' for p in design.spec.properties):
        raise HarnessError('the spec states no assertion')
    return Model(
        'conformance',
        _dut_without_properties(job, design) + _spec(job, design) +
        _with_dut('pf_conformance.v'),
        [('pf_conformance.v', pair_top(design.ports, True))], [design.dut_il, design.spec_il],
        'the spec holds for the outputs of the DUT on every input in the domain',
        'counterexample found: the spec does not hold for the outputs of the DUT')


def uniqueness(job, design):
    """A property spec allows at most one output for each input in the domain: its
    assertions become assumptions on two sets of outputs, which must then be equal. The DUT
    is not read; its elaborated ports give the interface."""
    return Model(
        'uniqueness',
        _spec(job, design, ['chformal -assert -assert2assume']) + [
            'read_verilog -formal pf_uniqueness.v',
            'hierarchy -top pf_top', 'proc', 'flatten'] + yosys.LOWER_PROPERTIES,
        [('pf_uniqueness.v', uniqueness_top(design.ports))], [design.spec_il],
        'at most one output satisfies the spec for every input in the domain',
        'counterexample found: two different outputs satisfy the spec for the same input')


def composition(job, design):
    """On every input in the domain, every property inside the DUT holds: the assumptions
    of the specs bound to its submodules, and of any submodule or RTL inside it, and every
    assertion there. The domain is that of the spec, or of the DUT if it is its own spec."""
    if not inner_properties(job, design):
        raise HarnessError('nothing to prove')
    kind = job.scope['spec_kind']
    proven = 'every property inside the DUT holds on every input in the domain'
    failed = 'counterexample found: a property inside the DUT does not hold'
    dut = _load(design.dut_il, job.scope['dut'], 'pf_dut')
    if kind == 'rtl':
        script = (dut + _inner_assumptions_to_assertions('pf_dut') + _flatten('pf_dut') +
                  ['setundef -undriven -anyseq pf_dut'] + yosys.LOWER_PROPERTIES)
        return Model('composition', script, [], [design.dut_il], proven, failed)
    # The DUT is not its own spec: all of its assumptions become assertions. The spec only
    # brings its domain.
    script = (dut + ['chformal -assume -assume2assert'] + _flatten('pf_dut') +
              ['setundef -undriven -anyseq pf_dut', 'design -stash pf_dut_design'] +
              _spec(job, design, ['chformal -assert -remove']) + _with_dut('pf_composition.v'))
    return Model('composition', script,
                 [('pf_composition.v', pair_top(design.ports, kind == 'properties'))],
                 [design.dut_il, design.spec_il], proven, failed)


def inner_properties(job, design):
    """The properties that composition proves: all those inside the DUT, with its bound
    specs, but the domain of an RTL-as-spec DUT, which are its own assumptions."""
    rtl = job.scope['spec_kind'] == 'rtl'
    return [p for p in design.dut.properties
            if not (rtl and p.own and p.flavor == 'assume')]


# Generated top modules ------------------------------------------------------------------

def split_ports(ports):
    """Inputs and outputs of the DUT, as sorted lists of (name, width)."""
    odd = sorted(n for n in ports if not _IDENT.match(n))
    if odd:
        raise HarnessError('port names that are not plain identifiers: {}'.format(odd))
    other = sorted(n for n, (d, _) in ports.items() if d not in ('input', 'output'))
    if other:
        raise HarnessError('ports that are neither inputs nor outputs: {}'.format(other))
    ins = sorted((n, w) for n, (d, w) in ports.items() if d == 'input')
    outs = sorted((n, w) for n, (d, w) in ports.items() if d == 'output')
    if not outs:
        raise HarnessError('the DUT has no outputs')
    return ins, outs


def _module(header, ports, body):
    decls = ',\n'.join('  input [{}:0] {}'.format(w - 1, n) for n, w in ports)
    return '\n'.join(['// Generated by pulp-formal. ' + header,
                      'module pf_top (', decls, ');'] + body + ['endmodule', ''])


def _instance(module, name, conns):
    return '  {} {} ({});'.format(module, name, ', '.join(
        '.{}({})'.format(port, sig) for port, sig in conns))


def pair_top(ports, outputs_to_spec):
    """The DUT and the spec on the same inputs. With `outputs_to_spec`, for a property spec,
    the outputs of the DUT are inputs of the spec too; otherwise the outputs of an executable
    spec are left open."""
    ins, outs = split_ports(ports)
    inputs = [(n, 'in_' + n) for n, _ in ins]
    outputs = [(n, 'out_' + n) for n, _ in outs]
    return _module(
        'The DUT and its spec, on the same inputs.',
        [('in_' + n, w) for n, w in ins],
        ['  wire [{}:0] out_{};'.format(w - 1, n) for n, w in outs] + [
            _instance('pf_dut', 'i_dut', inputs + outputs),
            _instance('pf_spec', 'i_spec', inputs + (outputs if outputs_to_spec else []))])


def uniqueness_top(ports):
    """Two sets of output values for the same inputs, both satisfying the spec: they must be
    equal."""
    ins, outs = split_ports(ports)
    shared = [(n, 'in_' + n) for n, _ in ins]

    def outputs(p):
        return [(n, p + n) for n, _ in outs]

    def concat(p):
        return '{' + ', '.join(p + n for n, _ in outs) + '}'

    return _module(
        'At most one output satisfies the spec for each input.',
        [('in_' + n, w) for n, w in ins] + [(p + n, w) for p in ('a_', 'b_') for n, w in outs],
        [_instance('pf_spec', 'i_a', shared + outputs('a_')),
         _instance('pf_spec', 'i_b', shared + outputs('b_')),
         '  always @* assert ({} == {});'.format(concat('a_'), concat('b_'))])
