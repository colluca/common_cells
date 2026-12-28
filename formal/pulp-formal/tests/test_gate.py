# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""End-to-end tests of the gate on the fixture IP.

Each test feeds the runner a faulty implementation or a faulty specification, and checks
that it is rejected with the right status. The positive control checks that the correct
fixture passes, so the negative results cannot come from a gate that rejects everything.
"""

import json
from unittest import mock

import pytest

from conftest import all_equal, statuses
from pulp_formal import frontend
from pulp_formal.report import ERROR, FAILED, MISSING, PROVEN, VERIFIED_FOR_DECLARED_CONFIGURATIONS

ALL_WIDTHS = range(1, 9)
OBLIGATIONS = ('interface', 'fragment', 'spec.domain_determinism', 'spec.determinism',
               'spec.domain', 'conformance')


def assert_not_accepted(rc, report):
    assert rc != 0
    assert report['claim'] != VERIFIED_FOR_DECLARED_CONFIGURATIONS


# Positive control -----------------------------------------------------------------------

def test_correct_design_is_proven(fx):
    rc, report = fx.prove()
    assert rc == 0
    for ob in OBLIGATIONS:
        assert all_equal(report, ob, ALL_WIDTHS, PROVEN)
    assert report['claim'] == VERIFIED_FOR_DECLARED_CONFIGURATIONS
    assert report['domain']['parameters'] == {'Width': {'range': [1, 8]}, 'Leading': [0, 1]}


def test_scope_without_parameters_proves_the_default_configuration(fx):
    fx.edit_scope(lambda s: s.pop('parameters'))
    rc, report = fx.prove()
    assert rc == 0
    assert report['claim'] == VERIFIED_FOR_DECLARED_CONFIGURATIONS
    assert report['domain']['declared_configurations'] == 1
    assert report['domain']['proven_configurations'] == ['default']
    assert {o['id'] for o in report['obligations'] if o.get('config')} == {
        'default:' + ob for ob in OBLIGATIONS}


# Faulty implementations -----------------------------------------------------------------

def test_bug_at_one_width_only(fx):
    fx.mutate('rtl/fixture_lzc.sv', "assign cnt_o   = 1'b0;", "assign cnt_o   = 1'b1;")
    rc, report = fx.prove(widths='1,2,3')
    assert all_equal(report, 'conformance', (1,), FAILED)
    assert all_equal(report, 'conformance', (2, 3), PROVEN)
    assert_not_accepted(rc, report)
    failed = [o for o in report['obligations'] if o['status'] == FAILED]
    assert all(o['evidence'].endswith('.vcd') for o in failed)


def test_wrong_empty_flag(fx):
    fx.mutate('rtl/fixture_lzc.sv', 'assign empty_o = ~|in_i;', 'assign empty_o = |in_i;')
    rc, report = fx.prove(widths='2,3')
    assert all_equal(report, 'conformance', (2, 3), FAILED)
    assert_not_accepted(rc, report)


# Broken sources -------------------------------------------------------------------------

def test_missing_source_is_an_error(fx):
    fx.flist.write_text(fx.flist.read_text() + 'rtl/missing.sv\n')
    rc, report = fx.prove(widths='2')
    for ob in ('interface', 'fragment', 'spec.domain_determinism', 'spec.determinism',
               'spec.domain'):
        assert all_equal(report, ob, (2,), ERROR)
    assert all_equal(report, 'conformance', (2,), MISSING)
    assert_not_accepted(rc, report)


def test_results_of_an_earlier_run_are_not_reused(fx):
    rc, report = fx.prove(widths='2')
    assert all_equal(report, 'interface', (2,), PROVEN)
    # The DUT still elaborates, the spec no longer does.
    fx.flist.write_text(fx.flist.read_text().replace('spec/fixture_lzc_spec.sv\n', ''))
    rc, report = fx.prove(widths='2')
    for ob in ('interface', 'fragment', 'spec.domain_determinism', 'spec.determinism',
               'spec.domain'):
        assert all_equal(report, ob, (2,), ERROR)
    assert all_equal(report, 'conformance', (2,), MISSING)
    assert_not_accepted(rc, report)


def test_parameter_that_the_dut_does_not_declare_is_an_error(fx):
    # slang ignores it, so the DUT would be proven at the default of the parameter meant.
    fx.edit_scope(lambda s: s.update(parameters={'Widht': [2]}))
    rc, report = fx.prove()
    results = {o.get('obligation'): o for o in report['obligations']}
    assert results['interface']['status'] == ERROR and 'Widht' in results['interface']['detail']
    assert results['conformance']['status'] == MISSING
    assert_not_accepted(rc, report)


# Undeclared outputs ---------------------------------------------------------------------

def add_extra_output(fx):
    fx.mutate('rtl/fixture_lzc.sv',
                     'output logic                empty_o\n);',
                     "output logic                empty_o,\n  output logic dbg_o\n);\n"
                     "  assign dbg_o = 1'b0;")


def test_extra_output_fails_interface(fx):
    add_extra_output(fx)
    rc, report = fx.prove(widths='2')
    assert all_equal(report, 'interface', (2,), FAILED)
    # A spec port the DUT lacks has no type in a harness: the spec is not checked either.
    assert all_equal(report, 'spec.determinism', (2,), MISSING)
    assert all_equal(report, 'conformance', (2,), MISSING)
    assert_not_accepted(rc, report)


@pytest.mark.yosys_only
def test_miter_rejects_port_mismatch_without_interface_check(fx):
    # Defence in depth: even if the interface check were wrong, the miter refuses to
    # compare designs with different ports.
    def lenient(*args):
        return {'status': PROVEN, 'detail': 'forced', 'evidence': None}

    add_extra_output(fx)
    with mock.patch.object(frontend, 'interface', lenient):
        rc, report = fx.prove(widths='2')
    assert all_equal(report, 'conformance', (2,), ERROR)
    assert_not_accepted(rc, report)


# Faulty specifications ------------------------------------------------------------------

def test_spec_with_undefined_output_fails_determinism(fx):
    fx.mutate('spec/fixture_lzc_spec.sv', "cnt_o   = '0;", "cnt_o   = 'x;")
    rc, report = fx.prove(widths='2,3')
    assert all_equal(report, 'spec.determinism', (2, 3), FAILED)
    assert all_equal(report, 'conformance', (2, 3), MISSING)
    assert_not_accepted(rc, report)


def test_spec_output_hidden_from_uniform_resolution_fails_determinism(fx):
    # u1 ^ u2 is 0 whether all undriven bits are resolved to 0 or all to 1, but 1 when
    # they are resolved differently, so the output is still undefined.
    fx.mutate('spec/fixture_lzc_spec.sv',
                  "  always_comb begin\n    logic found;\n    found   = 1'b0;\n"
                  "    cnt_o   = '0;",
                  "  logic u1, u2;\n\n  always_comb begin\n    logic found;\n"
                  "    found   = 1'b0;\n    cnt_o   = CntWidth'(u1 ^ u2);")
    rc, report = fx.prove(widths='2,3')
    assert all_equal(report, 'spec.determinism', (2, 3), FAILED)
    assert all_equal(report, 'conformance', (2, 3), MISSING)
    assert_not_accepted(rc, report)


def test_wrong_spec_is_caught(fx):
    fx.mutate('spec/fixture_lzc_spec.sv', 'in_i[Leading ?', 'in_i[!Leading ?')
    rc, report = fx.prove(widths='2,3')
    assert all_equal(report, 'conformance', (2, 3), FAILED)
    assert_not_accepted(rc, report)


def test_stateful_design_is_unsupported(fx):
    fx.mutate('rtl/fixture_lzc.sv', 'assign empty_o = ~|in_i;',
                  'logic q;\n    always_latch if (in_i[0]) q = in_i[1];\n'
                  '    assign empty_o = ~|in_i | q;')
    rc, report = fx.prove(widths='2')
    assert statuses(report, 'fragment', (2,)) == {(2, 0): 'UNSUPPORTED', (2, 1): 'UNSUPPORTED'}
    assert all_equal(report, 'conformance', (2,), MISSING)
    assert_not_accepted(rc, report)


def test_report_records_tools(fx, backend):
    fx.prove(widths='2')
    report = json.loads(fx.report_path().read_text())
    assert report['tools']['backend'] == backend
    assert set(report['tools']) == {'yosys', 'backend', {'yosys': 'sby', 'jasper': 'jasper'}[backend]}
