# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""End-to-end tests of sequential IPs, on the counter fixture, with the Jasper backend.

Every register starts with an arbitrary value; reset is asserted in cycle 0 and free from
cycle 1; every output is checked in every cycle, from cycle 0. Each test feeds the runner a
faulty implementation, spec or clocking, and checks that it is never accepted; the positive
control checks that the correct fixture is.
"""

import pytest

from conftest import FixtureRun
from pulp_formal import jasper_backend as jasper
from pulp_formal.report import (ERROR, FAILED, MISSING, PROVEN, TIMEOUT, UNKNOWN, UNSUPPORTED,
                                VERIFIED)

DUT = 'rtl/fixture_counter.sv'
SPEC = 'spec/fixture_counter_spec.sv'
OBLIGATIONS = ('interface', 'fragment', 'spec.domain_determinism', 'spec.determinism',
               'spec.domain', 'conformance', 'composition')


@pytest.fixture
def ctr(tmp_path, backend):
    return FixtureRun(tmp_path, 'counter', 'fixture_counter', backend)


def status(report, obligation, width):
    [o] = [o for o in report['obligations'] if o['id'] == 'Width={}:{}'.format(width, obligation)]
    return o['status']


def detail(report, obligation, width):
    [o] = [o for o in report['obligations'] if o['id'] == 'Width={}:{}'.format(width, obligation)]
    return o['detail']


def prove(ctr, widths, timeout=None):
    ctr.edit_scope(lambda s: s['parameters'].update(Width=list(widths)))
    argv = ['prove', ctr.dut, '--scope', ctr.scope, '--flist', ctr.flist,
            '--builddir', ctr.builddir, '--backend', ctr.backend]
    if timeout:
        argv += ['--timeout', timeout]
    rc, _ = ctr.run(*argv)
    return rc, ctr.report()


def assert_not_accepted(rc, report):
    assert rc != 0
    assert report['claim'] != VERIFIED


def add(ctr, path, text):
    """Add `text` at the end of the body of the module in `path`."""
    ctr.mutate(path, '\nendmodule', '\n{}\n\nendmodule'.format(text))


# Positive control -----------------------------------------------------------------------

@pytest.mark.jasper_only
def test_correct_design_is_proven(ctr):
    rc, report = prove(ctr, (1, 2, 3))
    assert rc == 0
    for w in (1, 2, 3):
        for ob in OBLIGATIONS:
            assert status(report, ob, w) == PROVEN, (w, ob)
    assert report['claim'] == VERIFIED
    # The RTL's own assertion, in full SVA, is proven by composition.
    assert 'every property inside the DUT holds' in detail(report, 'composition', 2)
    assert 'initial state' in detail(report, 'spec.determinism', 2)


@pytest.mark.yosys_only
def test_yosys_backend_skips_sequential_designs(ctr):
    rc, out = ctr.run('prove', ctr.dut, '--scope', ctr.scope, '--flist', ctr.flist,
                      '--builddir', ctr.builddir, '--backend', ctr.backend)
    assert rc == 0
    assert 'skipped' in out
    assert not ctr.report_path().exists()


# Faulty implementations -----------------------------------------------------------------

@pytest.mark.jasper_only
def test_wrong_at_wraparound(ctr):
    # Saturates instead of wrapping around.
    ctr.mutate(DUT, "q_q <= q_q + 1'b1;", "q_q <= (q_q == '1) ? q_q : q_q + 1'b1;")
    rc, report = prove(ctr, (2, 3))
    assert status(report, 'conformance', 2) == FAILED
    assert status(report, 'conformance', 3) == FAILED
    assert 'pf_equal_q_o' in detail(report, 'conformance', 3)
    assert_not_accepted(rc, report)


@pytest.mark.jasper_only
def test_reset_after_cycle_0_is_explored(ctr):
    # A property of the RTL that only a reset after its release violates: Jasper's default
    # reset analysis, which holds reset inactive after it, would prove it. A bug in the
    # outputs on a later reset is caught in cycle 0 already: the power-up state is arbitrary,
    # so any state that a later reset can start from is a possible state in cycle 0.
    add(ctr, DUT, '  never_reset_again: assert property (@(posedge clk_i) '
                  'rst_ni ##1 rst_ni |=> rst_ni);')
    rc, report = prove(ctr, (2,))
    assert status(report, 'conformance', 2) == PROVEN
    assert status(report, 'composition', 2) == FAILED
    assert 'never_reset_again' in detail(report, 'composition', 2)
    assert_not_accepted(rc, report)


@pytest.mark.jasper_only
def test_design_that_needs_a_two_cycle_reset_fails(ctr):
    # step_q is set by a reset delayed by one cycle: it is 1 in time only if reset lasts two
    # cycles. A one-cycle reset straight after power-up is covered, so this is caught.
    ctr.mutate(DUT, "q_q <= q_q + 1'b1;", 'q_q <= q_q + step_q;')
    ctr.mutate(DUT, '  logic [Width-1:0] q_q;\n',
               '  logic [Width-1:0] q_q;\n  logic rst_q, step_q;\n\n'
               '  always_ff @(posedge clk_i) rst_q <= rst_ni;\n'
               "  always_ff @(posedge clk_i) if (!rst_q) step_q <= 1'b1;\n")
    rc, report = prove(ctr, (2,))
    assert status(report, 'conformance', 2) == FAILED
    assert_not_accepted(rc, report)


@pytest.mark.jasper_only
def test_design_that_relies_on_an_initial_value_fails(ctr):
    # inv_q is never reset: only its declared initial value makes it 0. Registers start with
    # an arbitrary value, so declared initial values are ignored.
    ctr.mutate(DUT, '  assign q_o    = q_q;',
               "  logic inv_q = 1'b0;\n  always_ff @(posedge clk_i) inv_q <= inv_q;\n"
               '  assign q_o    = q_q ^ {Width{inv_q}};')
    rc, report = prove(ctr, (2,))
    assert status(report, 'conformance', 2) == FAILED
    assert_not_accepted(rc, report)


@pytest.mark.jasper_only
def test_failing_assertion_of_the_rtl_fails_composition(ctr):
    ctr.mutate(DUT, "|=> q_o == $past(q_o) + 1'b1);", "|=> q_o == $past(q_o) + 2'd2);")
    rc, report = prove(ctr, (2,))
    assert status(report, 'conformance', 2) == PROVEN
    assert status(report, 'composition', 2) == FAILED
    assert 'i_dut.counts' in detail(report, 'composition', 2)
    assert_not_accepted(rc, report)


@pytest.mark.jasper_only
def test_bounded_result_is_not_proven(ctr):
    # The spec differs from the DUT only once the count reaches 2**31, which no engine
    # reaches in time; nor can the difference be proven absent. The result is never PROVEN.
    ctr.mutate(SPEC, '  assign q_o    = count;',
               "  assign q_o    = (count == {1'b1, {Width-1{1'b0}}}) ? '0 : count;")
    rc, report = prove(ctr, (32,), timeout=20)
    assert status(report, 'spec.determinism', 32) == PROVEN
    assert status(report, 'conformance', 32) in (UNKNOWN, TIMEOUT, FAILED)
    assert_not_accepted(rc, report)


def test_only_proven_targets_prove_a_model():
    # Bounded proofs, abstraction counterexamples and anything else Jasper did not decide
    # are UNKNOWN, never PROVEN or FAILED.
    for jg, expected in [('proven', PROVEN), ('cex', FAILED), ('undetermined', UNKNOWN),
                         ('bounded_proven', UNKNOWN), ('ar_cex', UNKNOWN),
                         ('marked_proven', UNKNOWN), ('unprocessed', UNKNOWN)]:
        session = jasper.Session(0, 'log', [['begin', 'm'], ['targets', 'm', '1'],
                                            ['status', 'm', 'top.p', jg], ['end', 'm']], '')
        assert jasper.verdict(session, 'm')['status'] == expected, jg
    for jg, expected in [('covered', PROVEN), ('unreachable', FAILED), ('undetermined', UNKNOWN)]:
        session = jasper.Session(0, 'log', [['begin', 'm'], ['targets', 'm', '1'],
                                            ['status', 'm', 'pf_c', jg], ['end', 'm']], '')
        assert jasper.verdict(session, 'm', cover=True)['status'] == expected, jg


def test_model_that_did_not_finish_proves_nothing():
    for records in ([], [['begin', 'm']], [['begin', 'm'], ['targets', 'm', '2'],
                                           ['status', 'm', 'top.p', 'proven'], ['end', 'm']],
                    [['begin', 'm'], ['error', 'm', 'ERROR (X)'], ['end', 'm']]):
        session = jasper.Session(0, 'log', records, '')
        assert jasper.verdict(session, 'm')['status'] == ERROR
    session = jasper.Session(None, 'log', [], '')
    assert jasper.verdict(session, 'm')['status'] == TIMEOUT
    # A model that should have one target but has none proves nothing either.
    session = jasper.Session(0, 'log', [['begin', 'm'], ['targets', 'm', '0'], ['end', 'm']], '')
    assert jasper.verdict(session, 'm', expected=1)['status'] == ERROR


# Faulty specs and domains ---------------------------------------------------------------

@pytest.mark.jasper_only
def test_spec_that_depends_on_its_initial_state_fails_determinism(ctr):
    # The count of the spec is never reset.
    ctr.mutate(SPEC, "  always_ff @(posedge clk_i or negedge rst_ni) begin\n"
                     "    if (!rst_ni) count <= '0;\n    else if (clr_i)",
               '  always_ff @(posedge clk_i) begin\n    if (clr_i)')
    rc, report = prove(ctr, (2,))
    assert status(report, 'spec.determinism', 2) == FAILED
    assert 'initial state' in detail(report, 'spec.determinism', 2)
    assert status(report, 'conformance', 2) == MISSING
    assert_not_accepted(rc, report)


@pytest.mark.jasper_only
def test_inputs_outside_a_sequential_domain_are_not_checked(ctr):
    # The DUT ignores a clear while disabled, which the domain excludes.
    ctr.mutate(DUT, '    end else if (clr_i) begin', '    end else if (clr_i && en_i) begin')
    add(ctr, SPEC, '  always_comb clear_when_enabled: assume (!clr_i || en_i);')
    rc, report = prove(ctr, (2,))
    for ob in OBLIGATIONS:
        assert status(report, ob, 2) == PROVEN, ob


@pytest.mark.jasper_only
def test_property_that_jasper_would_drop_is_unsupported(ctr):
    # Jasper ignores initial blocks without an error, so this domain would silently be lost.
    add(ctr, SPEC, '  initial clear_first: assume property (@(posedge clk_i) clr_i);')
    rc, report = prove(ctr, (2,))
    assert status(report, 'fragment', 2) == UNSUPPORTED
    assert 'initial block' in detail(report, 'fragment', 2)
    assert status(report, 'conformance', 2) == MISSING
    assert_not_accepted(rc, report)


@pytest.mark.jasper_only
def test_domain_that_excludes_the_reset_in_cycle_0_is_empty(ctr):
    add(ctr, SPEC, '  always_comb never_reset: assume (rst_ni);')
    rc, report = prove(ctr, (2,))
    assert status(report, 'spec.domain', 2) == FAILED
    assert 'empty' in detail(report, 'spec.domain', 2)
    assert status(report, 'conformance', 2) == MISSING
    assert_not_accepted(rc, report)


@pytest.mark.jasper_only
def test_domain_that_is_empty_through_a_multiplication_is_empty(ctr):
    # Jasper black-boxes multipliers by default, which frees their outputs: the domain would
    # then not be empty.
    add(ctr, SPEC, '  always_comb times_three: assume (count * 3 != count + count + count);')
    rc, report = prove(ctr, (2,))
    assert status(report, 'spec.domain', 2) == FAILED
    assert_not_accepted(rc, report)


# Clocking -------------------------------------------------------------------------------
# No structural clock check is needed: Jasper models a second clock and a gated clock, so a
# spec that ignores them is not accepted. If it did not, e.g. froze the registers on them,
# these specs would match.

@pytest.mark.jasper_only
def test_output_on_a_second_clock_is_not_accepted_against_a_spec_that_ignores_it(ctr):
    for path in (DUT, SPEC):
        ctr.mutate(path, '  input  logic             clk_i,',
                   '  input  logic             clk_i,\n  input  logic             clk2_i,\n'
                   '  output logic             q2_o,')
    add(ctr, DUT, '  always_ff @(posedge clk2_i or negedge rst_ni)\n'
                  "    if (!rst_ni) q2_o <= 1'b0; else q2_o <= en_i;")
    add(ctr, SPEC, "  assign q2_o = 1'b0;")
    rc, report = prove(ctr, (2,))
    assert status(report, 'conformance', 2) == FAILED
    assert 'pf_equal_q2_o' in detail(report, 'conformance', 2)
    assert_not_accepted(rc, report)


@pytest.mark.jasper_only
def test_gated_clock_is_not_accepted_against_a_spec_that_ignores_it(ctr):
    ctr.mutate(DUT, '  always_ff @(posedge clk_i or negedge rst_ni) begin',
               '  logic gclk;\n  assign gclk = clk_i & en_i;\n\n'
               '  always_ff @(posedge gclk or negedge rst_ni) begin')
    ctr.mutate(SPEC, '  assign q_o    = count;', "  assign q_o    = '0;")
    rc, report = prove(ctr, (2,))
    assert status(report, 'conformance', 2) == FAILED
    assert_not_accepted(rc, report)
