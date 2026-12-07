# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""End-to-end tests of the gate on a property spec of the fixture IP.

A property spec must be complete: for every input, at most one output satisfies it
(uniqueness) and at least one does (totality). As in test_gate, each negative test feeds the
runner a faulty spec, a faulty implementation or a tampered proof setup, and checks that it
is rejected with the right status.
"""

from unittest import mock

import pytest

from conftest import all_equal, tampered
from pulp_formal import checks, harness
from pulp_formal.report import BOUNDED, ERROR, FAILED, MISSING, PROVEN, VERIFIED

ALL_WIDTHS = range(1, 9)
PROPS = 'spec/fixture_lzc_props.sv'
OBLIGATIONS = ('interface', 'fragment', 'spec.determinism', 'spec.uniqueness',
               'spec.totality', 'conformance')
PROOFS = ('spec.uniqueness', 'spec.totality', 'conformance')


def prove(fx, widths=None, spec='fixture_lzc_props'):
    fx.edit_scope(lambda s: s.update(spec_kind='properties'))
    return fx.prove(widths, spec=spec)


def assert_not_accepted(rc, report):
    assert rc != 0
    assert report['claim'] != VERIFIED


# Positive control -----------------------------------------------------------------------

def test_correct_spec_is_proven(fx):
    rc, report = prove(fx)
    assert rc == 0
    for ob in OBLIGATIONS:
        assert all_equal(report, ob, ALL_WIDTHS, PROVEN)
    assert report['claim'] == VERIFIED
    assert report['spec'] == {'module': 'fixture_lzc_props', 'kind': 'properties'}


# Incomplete and unsatisfiable specs -----------------------------------------------------

@pytest.mark.parametrize('old, new', [
    # cnt_o is left free for an all-zero input.
    ("((in_i == '0) ? (cnt_o == '0) : first_one)", "((in_i == '0) ? 1'b1 : first_one)"),
    # empty_o is left free.
    ("(empty_o == (in_i == '0)) && ", ''),
])
def test_incomplete_spec_fails_uniqueness(fx, old, new):
    fx.mutate(PROPS, old, new)
    rc, report = prove(fx, widths='2,3')
    assert all_equal(report, 'spec.uniqueness', (2, 3), FAILED)
    # The DUT satisfies the weaker spec: only uniqueness shows that it is incomplete.
    assert all_equal(report, 'conformance', (2, 3), PROVEN)
    assert_not_accepted(rc, report)
    failed = [o for o in report['obligations'] if o['status'] == FAILED]
    assert all(o['evidence'].endswith('.vcd') for o in failed)


def test_unsatisfiable_spec_fails_totality(fx):
    # No output satisfies the spec for an all-zero input. Uniqueness holds vacuously there.
    fx.mutate(PROPS, "(cnt_o == '0)", "(cnt_o == '0 && cnt_o[0])")
    rc, report = prove(fx, widths='2,3')
    assert all_equal(report, 'spec.uniqueness', (2, 3), PROVEN)
    assert all_equal(report, 'conformance', (2, 3), FAILED)
    assert all_equal(report, 'spec.totality', (2, 3), MISSING)
    assert_not_accepted(rc, report)


def test_undefined_spec_fails_determinism(fx):
    fx.mutate(PROPS, "(cnt_o == '0)", "(cnt_o == 'x)")
    rc, report = prove(fx, widths='2,3')
    assert all_equal(report, 'spec.determinism', (2, 3), FAILED)
    for ob in PROOFS:
        assert all_equal(report, ob, (2, 3), MISSING)
    assert_not_accepted(rc, report)


# Faulty implementation ------------------------------------------------------------------

def test_wrong_dut_fails_conformance(fx):
    fx.mutate('rtl/fixture_lzc.sv', 'assign empty_o = ~|in_i;', 'assign empty_o = |in_i;')
    rc, report = prove(fx, widths='2,3')
    assert all_equal(report, 'spec.uniqueness', (2, 3), PROVEN)
    assert all_equal(report, 'conformance', (2, 3), FAILED)
    # The DUT is the witness of totality, so totality is not established either.
    assert all_equal(report, 'spec.totality', (2, 3), MISSING)
    assert_not_accepted(rc, report)


# Interface ------------------------------------------------------------------------------

@pytest.mark.parametrize('old, new', [
    # An extra output besides holds_o.
    ('output logic                holds_o\n);',
     "output logic                holds_o,\n  output logic extra_o\n);\n"
     "  assign extra_o = 1'b0;"),
    # An output port of the DUT with the wrong width.
    ('input  logic [CntWidth-1:0] cnt_o,', 'input  logic [CntWidth:0]   cnt_o,'),
])
def test_spec_with_wrong_ports_fails_interface(fx, old, new):
    fx.mutate(PROPS, old, new)
    rc, report = prove(fx, widths='2')
    assert all_equal(report, 'interface', (2,), FAILED)
    for ob in PROOFS:
        assert all_equal(report, ob, (2,), MISSING)
    assert_not_accepted(rc, report)


def test_executable_spec_is_not_a_property_spec(fx):
    rc, report = prove(fx, widths='2', spec='fixture_lzc_spec')
    assert all_equal(report, 'interface', (2,), FAILED)
    assert_not_accepted(rc, report)


def test_interface_requirements_of_property_specs():
    ev = 'log'
    spec = {'a_i': ('input', 1), 'holds_o': ('output', 1)}
    no_outputs = checks._interface({'a_i': ('input', 1)}, spec, 'properties', ev)
    assert no_outputs['status'] == FAILED and 'no outputs' in no_outputs['detail']
    clash = checks._interface({'holds_o': ('output', 1)}, {}, 'properties', ev)
    assert clash['status'] == FAILED and 'holds_o' in clash['detail']


def test_harness_rejects_ports_it_cannot_represent():
    with pytest.raises(harness.HarnessError, match='plain identifiers'):
        harness.conformance_top({'a i': ('input', 1), 'z_o': ('output', 1)})
    with pytest.raises(harness.HarnessError, match='neither inputs nor outputs'):
        harness.uniqueness_top({'io': ('inout', 1), 'z_o': ('output', 1)})


# Tampered proof setups ------------------------------------------------------------------

def without_model_checks(text):
    return '\n'.join(l for l in text.splitlines() if not l.startswith('select ')) + '\n'


@pytest.mark.parametrize('proof, obligation', [
    ('uniqueness', 'spec.uniqueness'),
    ('conformance', 'conformance'),
])
def test_added_assumption_is_rejected(fx, proof, obligation):
    def edit(text):
        return without_model_checks(text).replace(
            'chformal -lower', 'chformal -lower\nchformal -assert -assert2assume')

    with tampered(proof, edit):
        rc, report = prove(fx, widths='2')
    assert all_equal(report, obligation, (2,), ERROR)
    errors = [o['detail'] for o in report['obligations'] if o['status'] == ERROR]
    assert all('rejected by audit' in d and '$assume' in d for d in errors)
    assert_not_accepted(rc, report)


def test_dropped_assertion_is_rejected(fx):
    real = harness.uniqueness_top

    def no_assert(ports):
        return '\n'.join(l for l in real(ports).splitlines() if 'assert' not in l) + '\n'

    with mock.patch.object(harness, 'uniqueness_top', no_assert), \
            tampered('uniqueness', without_model_checks):
        rc, report = prove(fx, widths='2')
    assert all_equal(report, 'spec.uniqueness', (2,), ERROR)
    errors = [o['detail'] for o in report['obligations'] if o['status'] == ERROR]
    assert all('0 assertions' in d for d in errors)
    assert_not_accepted(rc, report)


def test_bounded_uniqueness_is_not_a_proof(fx):
    with tampered('uniqueness', lambda text: text.replace('mode prove', 'mode bmc')):
        rc, report = prove(fx, widths='2')
    assert all_equal(report, 'spec.uniqueness', (2,), BOUNDED)
    assert_not_accepted(rc, report)
