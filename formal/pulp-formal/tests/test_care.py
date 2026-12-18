# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""End-to-end tests of care masks, and of domains on the state of the spec.

A spec may give an output `o` of the DUT a care mask, an output `o_care`: only the bits that
it cares are checked, and they must be determined. The combinational tests run on the lzc
fixture, with either backend; the sequential ones on the counter fixture and on the FIFO
fixture, whose spec is a queue that cares its data only while it holds some, and whose domain
reads its own state: no push when full, no pop when empty.
"""

import pytest

from conftest import FixtureRun, all_equal
from pulp_formal.report import FAILED, MISSING, PROVEN, VERIFIED

LZC_DUT = 'rtl/fixture_lzc.sv'
LZC_SPEC = 'spec/fixture_lzc_spec.sv'
LZC_PROPS = 'spec/fixture_lzc_props.sv'
WIDTHS = (2, 3)


def assert_not_accepted(rc, report):
    assert rc != 0
    assert report['claim'] != VERIFIED


def add_lzc_mask(fx, path, direction='output', width='CntWidth', value="{CntWidth{|in_i}}",
                 name='cnt_o_care'):
    """Give `cnt_o` of the lzc spec in `path` a care mask: by default, the count is cared
    only if the input has a one. No value leaves it unassigned."""
    fx.mutate(path, 'empty_o\n);', 'empty_o,\n  {} logic [{}-1:0] {}\n);'.format(
        direction, width, name))
    if value is not None:
        fx.mutate(path, '\nendmodule', '\n  assign {} = {};\n\nendmodule'.format(name, value))


def details(report, obligation):
    return [o['detail'] for o in report['obligations'] if o.get('obligation') == obligation]


# Combinational, executable spec ---------------------------------------------------------

def test_bits_that_are_not_cared_are_not_checked(fx):
    # The DUT counts up to the far end for an all-zero input, where the spec says 0.
    fx.mutate(LZC_DUT, "      cnt_o = '0;\n      for", "      cnt_o = '1;\n      for")
    rc, report = fx.prove(widths='2,3')
    assert all_equal(report, 'conformance', WIDTHS, FAILED)
    assert_not_accepted(rc, report)
    # The count is not cared for an all-zero input.
    add_lzc_mask(fx, LZC_SPEC)
    rc, report = fx.prove()
    assert rc == 0
    assert all_equal(report, 'interface', WIDTHS, PROVEN)
    assert all("care masks ['cnt_o_care']" in d for d in details(report, 'interface'))
    assert all_equal(report, 'conformance', WIDTHS, PROVEN)
    assert report['claim'] == VERIFIED


def test_bits_that_are_cared_are_checked(fx):
    add_lzc_mask(fx, LZC_SPEC)
    # Wrong for an input with a one: the count of the last one, not the first.
    fx.mutate(LZC_DUT, '    // Scan from the far end, so that the last hit is the first one.\n'
                       '    always_comb begin\n'
                       "      cnt_o = '0;\n"
                       '      for (int i = int\'(Width) - 1; i >= 0; i--) begin',
              '    always_comb begin\n'
              "      cnt_o = '0;\n"
              '      for (int i = 0; i < int\'(Width); i++) begin')
    rc, report = fx.prove(widths='2,3')
    assert all_equal(report, 'conformance', WIDTHS, FAILED)
    assert_not_accepted(rc, report)


def test_undefined_care_mask_fails_determinism(fx):
    add_lzc_mask(fx, LZC_SPEC, value="{CntWidth{|in_i}} ^ {CntWidth{1'bx}}")
    rc, report = fx.prove(widths='2,3')
    assert all_equal(report, 'spec.determinism', WIDTHS, FAILED)
    assert all_equal(report, 'conformance', WIDTHS, MISSING)
    assert_not_accepted(rc, report)


def test_output_may_be_undefined_where_it_is_not_cared(fx):
    # Undefined for an all-zero input, which the mask does not care.
    fx.mutate(LZC_SPEC, "cnt_o   = '0;", "cnt_o   = 'x;")
    add_lzc_mask(fx, LZC_SPEC)
    rc, report = fx.prove(widths='2,3')
    assert rc == 0
    assert all_equal(report, 'spec.determinism', WIDTHS, PROVEN)
    assert all_equal(report, 'conformance', WIDTHS, PROVEN)


@pytest.mark.parametrize('kw', [
    {'width': 'CntWidth + 1'},           # wider than its output
    {'name': 'count_care'},              # of no output
    {'direction': 'input'},              # not an output
])
def test_malformed_care_mask_fails_interface(fx, kw):
    if kw.get('direction') == 'input':
        kw['value'] = None
    add_lzc_mask(fx, LZC_SPEC, **kw)
    rc, report = fx.prove(widths='2')
    assert all_equal(report, 'interface', (2,), FAILED)
    assert all_equal(report, 'conformance', (2,), MISSING)
    assert_not_accepted(rc, report)


# Combinational, property spec -----------------------------------------------------------

def prove_props(fx, widths='2,3'):
    fx.edit_scope(lambda s: s.update(spec_kind='properties'))
    return fx.prove(widths, spec='fixture_lzc_props')


LEAVE_ZERO_COUNT_FREE = ("((in_i == '0) ? (cnt_o == '0) : first_one)",
                         "((in_i == '0) || first_one)")


def test_property_spec_must_determine_only_the_bits_it_cares(fx):
    fx.mutate(LZC_PROPS, *LEAVE_ZERO_COUNT_FREE)
    rc, report = prove_props(fx)
    assert all_equal(report, 'spec.uniqueness', WIDTHS, FAILED)
    assert_not_accepted(rc, report)
    add_lzc_mask(fx, LZC_PROPS)
    rc, report = prove_props(fx)
    assert rc == 0
    for ob in ('interface', 'spec.determinism', 'spec.uniqueness', 'spec.totality',
               'conformance'):
        assert all_equal(report, ob, WIDTHS, PROVEN), ob
    assert report['spec'] == {'module': 'fixture_lzc_props', 'kind': 'properties'}


def test_care_mask_of_a_property_spec_cannot_hide_an_output_it_reads(fx):
    # Every output is cared nowhere it is 1, so each output is equal to any other on the
    # bits that its own mask cares; but the masks of two outputs differ.
    fx.mutate(LZC_PROPS, *LEAVE_ZERO_COUNT_FREE)
    add_lzc_mask(fx, LZC_PROPS, value='~cnt_o')
    rc, report = prove_props(fx)
    assert all_equal(report, 'spec.uniqueness', WIDTHS, FAILED)
    assert_not_accepted(rc, report)


# Sequential -----------------------------------------------------------------------------

CTR_DUT = 'rtl/fixture_counter.sv'
CTR_SPEC = 'spec/fixture_counter_spec.sv'


@pytest.fixture
def ctr(tmp_path, backend):
    return FixtureRun(tmp_path, 'counter', 'fixture_counter', backend)


def ctr_status(report, obligation, width):
    [o] = [o for o in report['obligations'] if o['id'] == 'Width={}:{}'.format(width, obligation)]
    return o['status']


@pytest.mark.jasper_only
def test_synchronous_reset_output_is_cared_out_of_reset(ctr):
    # A synchronous reset leaves the count arbitrary in cycle 0, and unchanged in a cycle
    # with reset asserted.
    ctr.mutate(CTR_DUT, '  always_ff @(posedge clk_i or negedge rst_ni) begin',
               '  always_ff @(posedge clk_i) begin')
    ctr.edit_scope(lambda s: s['parameters'].update(Width=[2]))
    rc, report = ctr.prove()
    assert ctr_status(report, 'conformance', 2) == FAILED
    assert_not_accepted(rc, report)
    # Cared only with reset released.
    ctr.mutate(CTR_SPEC, '  output logic             wrap_o\n',
               '  output logic             wrap_o,\n'
               '  output logic [Width-1:0] q_o_care,\n'
               '  output logic             wrap_o_care\n')
    ctr.mutate(CTR_SPEC, '\nendmodule', '\n  assign q_o_care    = {Width{rst_ni}};\n'
                                        '  assign wrap_o_care = rst_ni;\n\nendmodule')
    rc, report = ctr.prove()
    assert rc == 0
    assert report['claim'] == VERIFIED


@pytest.fixture
def fifo(tmp_path, backend):
    return FixtureRun(tmp_path, 'fifo', 'fixture_fifo', backend)


FIFO_DUT = 'rtl/fixture_fifo.sv'
FIFO_SPEC = 'spec/fixture_fifo_spec.sv'
FIFO_OBLIGATIONS = ('interface', 'fragment', 'spec.domain_determinism', 'spec.determinism',
                    'spec.domain', 'conformance', 'composition')


def fifo_statuses(report, obligation):
    return {o['config']: o['status'] for o in report['obligations']
            if o.get('obligation') == obligation}


@pytest.mark.jasper_only
def test_fifo_is_proven_against_a_queue(fifo):
    # Its data is arbitrary while it is empty, which the mask does not care. The assumptions
    # of the DUT hold on the domain of the spec, which reads the state of the spec.
    rc, report = fifo.prove()
    assert rc == 0
    for ob in FIFO_OBLIGATIONS:
        assert set(fifo_statuses(report, ob).values()) == {PROVEN}, ob
    assert report['claim'] == VERIFIED


@pytest.mark.jasper_only
@pytest.mark.parametrize('fault, old, new, output', [
    # A push while popping keeps the stale entry.
    ('dropped', 'if (push) mem_q[wr_q] <= data_i;', 'if (push && !pop) mem_q[wr_q] <= data_i;',
     'data_o'),
    # A pop while pushing gives the head again.
    ('duplicated', 'if (pop) rd_q <= next(rd_q);', 'if (pop && !push) rd_q <= next(rd_q);',
     'data_o'),
    # The newest entry comes out first.
    ('reordered', 'assign data_o  = mem_q[rd_q];',
     "assign data_o  = mem_q[(wr_q == '0) ? PtrWidth'(Depth - 1) : wr_q - 1'b1];", 'data_o'),
    ('full', "assign full_o  = (cnt_q == UsageWidth'(Depth));",
     "assign full_o  = (cnt_q >= UsageWidth'(Depth - 1));", 'full_o'),
    ('empty', "assign empty_o = (cnt_q == '0);", "assign empty_o = (cnt_q <= 1);", 'empty_o'),
    ('usage', 'assign usage_o = cnt_q;', 'assign usage_o = full_o ? cnt_q - 1 : cnt_q;',
     'usage_o'),
])
def test_faulty_fifo_fails_conformance(fifo, fault, old, new, output):
    fifo.mutate(FIFO_DUT, old, new)
    fifo.edit_scope(lambda s: s['parameters'].update(Depth=[2, 3]))
    rc, report = fifo.prove()
    assert set(fifo_statuses(report, 'conformance').values()) == {FAILED}, fault
    assert all('pf_equal_' + output in d for d in details(report, 'conformance')), fault
    assert_not_accepted(rc, report)


@pytest.mark.jasper_only
def test_queue_without_a_care_mask_fails_determinism(fifo):
    # The head of an empty queue is its arbitrary initial state.
    fifo.mutate(FIFO_SPEC, '  output logic [DataWidth-1:0]  data_o,\n'
                           '  output logic [DataWidth-1:0]  data_o_care\n',
                '  output logic [DataWidth-1:0]  data_o\n')
    fifo.mutate(FIFO_SPEC, '  assign data_o_care = {DataWidth{!empty_o}};\n', '')
    fifo.edit_scope(lambda s: s['parameters'].update(Depth=[2]))
    rc, report = fifo.prove()
    assert set(fifo_statuses(report, 'spec.determinism').values()) == {FAILED}
    assert_not_accepted(rc, report)


@pytest.mark.jasper_only
def test_fifo_used_outside_the_domain_of_its_spec_fails_composition(fifo):
    # The assumption of the DUT is stricter than the domain of the spec, which allows a pop
    # when it holds one entry.
    fifo.mutate(FIFO_DUT, 'empty_o |-> !pop_i);', '(cnt_q <= 1) |-> !pop_i);')
    fifo.edit_scope(lambda s: s['parameters'].update(Depth=[2]))
    rc, report = fifo.prove()
    assert set(fifo_statuses(report, 'conformance').values()) == {PROVEN}
    assert set(fifo_statuses(report, 'composition').values()) == {FAILED}
    assert_not_accepted(rc, report)
