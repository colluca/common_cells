# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""What each proof proves: the model it runs on, built by the runner, never by hand.

A model is a Yosys script that builds a design with a single assertion, and the files the
script reads. The runner wraps it in a SymbiYosys configuration, runs it and audits it
(`proofs.py`), the same way for every proof.

The models of a property spec read a top module generated from the elaborated ports of the
DUT, never from the spec. It instantiates the elaborated DUT (`pf_dut`) and spec (`pf_spec`)
modules by name, so no parameter is passed twice. Each signal name starts with a prefix for
its role, so names cannot clash: `in_` for the inputs of the DUT, `out_` for its outputs, and
`a_` and `b_` for the two sets of output values of the uniqueness check.
"""

import dataclasses
import re

from . import yosys

# The single output of a property spec: set when the values on the output ports of the DUT
# are correct for the values on its input ports.
HOLDS = 'holds_o'

_IDENT = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*$')


@dataclasses.dataclass
class Model:
    """The model of one proof, and what its result means."""
    name: str          # names the run directory
    script: list       # Yosys commands that build the model
    files: list        # (name, text) of the files the script reads
    proven: str        # the theorem, if the proof passes
    failed: str        # what a counterexample shows


class HarnessError(Exception):
    """The DUT has ports that the generated top module cannot represent."""


def _read(job, top, name):
    """Elaborate `top` with the parameters of the job, and rename it to `name`."""
    return [yosys.read_slang(job.scope['flist'], job.cfg, top),
            'rename {} {}'.format(top, name)]


def _read_dut_and_spec(job):
    return (_read(job, job.scope['dut'], 'pf_dut') + ['design -stash pf_dut_design'] +
            _read(job, job.scope['spec'], 'pf_spec') +
            ['design -copy-from pf_dut_design -as pf_dut pf_dut',
             # Undefined DUT bits may take any value; the spec was shown not to depend on its
             # undefined bits by spec.determinism.
             'setundef -undriven -anyseq pf_dut',
             'setundef -undriven -zero pf_spec'])


def _read_top(name):
    """Read the generated top module `name`. Its immediate assertion is read as a $check cell,
    which `chformal -lower` turns into the $assert cell the model checks expect (a $check
    of another flavour would become a constraint cell, which they reject)."""
    return ['read_verilog -formal {}'.format(name),
            'hierarchy -top pf_top', 'proc', 'flatten', 'chformal -lower']


def executable_conformance(job):
    """The DUT equals an executable spec on every output, for every input."""
    return Model(
        'conformance',
        _read_dut_and_spec(job) + [
            # Compares every output port; fails if the port lists differ.
            'miter -equiv -flatten -make_assert pf_spec pf_dut pf_miter',
            'hierarchy -top pf_miter'],
        [],
        'DUT equals spec on all outputs for all inputs',
        'counterexample found')


def property_conformance(job, ports):
    """A property spec holds for the outputs of the DUT, on every input. `ports` are the
    elaborated ports of the DUT."""
    return Model(
        'conformance',
        _read_dut_and_spec(job) + _read_top('pf_conformance.v'),
        [('pf_conformance.v', conformance_top(ports))],
        'the spec holds for the outputs of the DUT on every input',
        'counterexample found: the spec does not hold for the outputs of the DUT')


def uniqueness(job, ports):
    """A property spec allows at most one output for each input. The DUT is not read; its
    elaborated `ports` give the interface."""
    return Model(
        'uniqueness',
        _read(job, job.scope['spec'], 'pf_spec') + ['setundef -undriven -zero pf_spec'] +
        _read_top('pf_uniqueness.v'),
        [('pf_uniqueness.v', uniqueness_top(ports))],
        'at most one output satisfies the spec for every input',
        'counterexample found: two different outputs satisfy the spec for the same input')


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


def conformance_top(ports):
    """The spec checks the outputs of the DUT, and must hold on every input."""
    ins, outs = split_ports(ports)
    dut = [(n, 'in_' + n) for n, _ in ins] + [(n, 'out_' + n) for n, _ in outs]
    return _module(
        'The spec must hold for the outputs of the DUT on every input.',
        [('in_' + n, w) for n, w in ins],
        ['  wire [{}:0] out_{};'.format(w - 1, n) for n, w in outs] + [
            '  wire holds;',
            _instance('pf_dut', 'i_dut', dut),
            _instance('pf_spec', 'i_spec', dut + [(HOLDS, 'holds')]),
            '  always @* assert (holds);'])


def uniqueness_top(ports):
    """Two sets of output values for the same inputs: if the spec holds for both, they must
    be equal."""
    ins, outs = split_ports(ports)
    shared = [(n, 'in_' + n) for n, _ in ins]

    def outputs(p):
        return [(n, p + n) for n, _ in outs]

    def concat(p):
        return '{' + ', '.join(p + n for n, _ in outs) + '}'

    return _module(
        'At most one output satisfies the spec for each input.',
        [('in_' + n, w) for n, w in ins] + [(p + n, w) for p in ('a_', 'b_') for n, w in outs],
        ['  wire holds_a, holds_b;',
         _instance('pf_spec', 'i_a', shared + outputs('a_') + [(HOLDS, 'holds_a')]),
         _instance('pf_spec', 'i_b', shared + outputs('b_') + [(HOLDS, 'holds_b')]),
         '  always @* if (holds_a && holds_b) assert ({} == {});'.format(
             concat('a_'), concat('b_'))])
