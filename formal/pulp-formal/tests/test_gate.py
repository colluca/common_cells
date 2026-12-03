# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""End-to-end tests of the gate on the fixture IP.

Each test feeds the runner a faulty implementation, a faulty specification or a tampered
proof setup, and checks that it is rejected with the right status. The positive control checks that the correct fixture passes, so the negative
results cannot come from a gate that rejects everything.
"""

import json
from unittest import mock

from conftest import all_equal, statuses
from pulp_formal import checks, conformance
from pulp_formal.report import BOUNDED, ERROR, FAILED, MISSING, PARTIAL, PROVEN, VERIFIED

ALL_WIDTHS = range(1, 9)


def assert_not_accepted(rc, report):
    assert rc != 0
    assert report['claim'] != VERIFIED


# Positive control -----------------------------------------------------------------------

def test_correct_design_is_proven(fx):
    rc, report = fx.prove()
    assert rc == 0
    for ob in ('interface', 'fragment', 'spec.determinism', 'conformance'):
        assert all_equal(report, ob, ALL_WIDTHS, PROVEN)
    assert report['claim'] == VERIFIED
    assert report['domain']['parameters'] == {'Width': {'range': [1, 8]}, 'Leading': [0, 1]}


def test_restricted_run_reports_the_rest_as_missing(fx):
    rc, report = fx.prove(widths='2,3')
    assert all_equal(report, 'conformance', (2, 3), PROVEN)
    assert all_equal(report, 'conformance', (1, 4, 8), MISSING)
    assert report['claim'] == PARTIAL
    assert_not_accepted(rc, report)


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
    for ob in ('interface', 'fragment', 'spec.determinism'):
        assert all_equal(report, ob, (2,), ERROR)
    assert all_equal(report, 'conformance', (2,), MISSING)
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
    assert all_equal(report, 'conformance', (2,), MISSING)
    assert_not_accepted(rc, report)


def test_miter_rejects_port_mismatch_without_interface_check(fx):
    # Defence in depth: even if the interface check were wrong, the miter refuses to
    # compare designs with different ports.
    real = checks.run_checks

    def lenient(job):
        res = real(job)
        res['interface'] = {'status': PROVEN, 'detail': 'forced', 'evidence': None}
        return res

    add_extra_output(fx)
    with mock.patch.object(checks, 'run_checks', lenient):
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


# Tampered proof setups ------------------------------------------------------------------

def tampered(edit):
    real = conformance.render_sby
    return mock.patch.object(conformance, 'render_sby', lambda job: edit(real(job)))


def test_dropped_assertion_is_rejected(fx):
    def edit(text):
        text = text.replace('-make_assert', '-make_outputs')
        return text.replace('select -assert-count 1 t:$assert\n', '')

    with tampered(edit):
        rc, report = fx.prove(widths='2')
    assert all_equal(report, 'conformance', (2,), ERROR)
    errors = [o['detail'] for o in report['obligations'] if o['status'] == ERROR]
    assert all('0 assertions' in d for d in errors)
    assert_not_accepted(rc, report)


def test_added_assumption_is_rejected(fx):
    def edit(text):
        text = '\n'.join(l for l in text.splitlines() if not l.startswith('select ')) + '\n'
        return text.replace('hierarchy -top pf_miter',
                            'hierarchy -top pf_miter\nchformal -assert -assert2assume')

    with tampered(edit):
        rc, report = fx.prove(widths='2')
    assert all_equal(report, 'conformance', (2,), ERROR)
    assert_not_accepted(rc, report)


def test_bounded_run_is_not_a_proof(fx):
    with tampered(lambda text: text.replace('mode prove', 'mode bmc')):
        rc, report = fx.prove(widths='2')
    assert all_equal(report, 'conformance', (2,), BOUNDED)
    assert_not_accepted(rc, report)


def test_report_records_tools_and_filters(fx):
    fx.prove(widths='2')
    report = json.loads(fx.report_path().read_text())
    assert set(report['tools']) == {'yosys', 'sby'}
    assert report['filters'] == {'Width': ['2']}
