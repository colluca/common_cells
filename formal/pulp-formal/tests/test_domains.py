# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""End-to-end tests of input domains, and of the properties a spec may state, on the fixture
IP.

The assumptions of a spec module define its input domain: every proof covers the inputs in
the domain only. The domain must be well defined and not empty, may depend on the inputs of
the DUT only, and comes from the spec, including the instances inside it: an assumption
in the DUT is an obligation. Only properties that a single-step proof checks soundly are supported.
"""

import pytest

from conftest import all_equal
from pulp_formal.report import ERROR, FAILED, MISSING, PROVEN, UNSUPPORTED, VERIFIED

SPEC = 'spec/fixture_lzc_spec.sv'
PROPS = 'spec/fixture_lzc_props.sv'
DUT = 'rtl/fixture_lzc.sv'
NONZERO = "  always_comb nonzero: assume (in_i != '0);"


def add(fx, path, text):
    """Add `text` at the end of the body of the module in `path`."""
    fx.mutate(path, '\nendmodule', '\n{}\n\nendmodule'.format(text))


def detail(report, obligation, width):
    [o] = [o for o in report['obligations'] if o['id'] == 'Leading=0,Width={}:{}'.format(
        width, obligation)]
    return o['detail']


def assert_not_accepted(rc, report):
    assert rc != 0
    assert report['claim'] != VERIFIED


# The domain restricts every proof -------------------------------------------------------

def test_inputs_outside_the_domain_are_not_checked(fx):
    # The DUT is wrong for an all-zero input only, which the domain excludes.
    fx.mutate(DUT, 'assign empty_o = ~|in_i;', "assign empty_o = 1'b0;")
    add(fx, SPEC, NONZERO)
    rc, report = fx.prove(widths='2,3')
    for ob in ('spec.domain_determinism', 'spec.determinism', 'spec.domain', 'conformance'):
        assert all_equal(report, ob, (2, 3), PROVEN)
    assert 'in the domain' in detail(report, 'conformance', 2)


def test_spec_may_be_undefined_outside_its_domain(fx):
    fx.mutate(SPEC, "cnt_o   = '0;", "cnt_o   = 'x;")
    add(fx, SPEC, NONZERO)
    rc, report = fx.prove(widths='2,3')
    assert all_equal(report, 'spec.determinism', (2, 3), PROVEN)
    assert all_equal(report, 'conformance', (2, 3), PROVEN)


def test_property_spec_needs_to_be_complete_on_its_domain_only(fx):
    # cnt_o is left free for an all-zero input, which the domain excludes.
    fx.mutate(PROPS, "((in_i == '0) ? (cnt_o == '0) : first_one)",
              "((in_i == '0) ? 1'b1 : first_one)")
    add(fx, PROPS, NONZERO)
    fx.edit_scope(lambda s: s.update(spec_kind='properties'))
    rc, report = fx.prove(widths='2,3', spec='fixture_lzc_props')
    for ob in ('spec.domain', 'spec.uniqueness', 'spec.totality', 'conformance'):
        assert all_equal(report, ob, (2, 3), PROVEN)


# The domain must be well defined --------------------------------------------------------

def test_domain_depending_on_undefined_bits_fails_domain_determinism(fx):
    add(fx, SPEC, "  logic u;\n  always_comb nonzero: assume (in_i != '0 || u);")
    rc, report = fx.prove(widths='2')
    assert all_equal(report, 'spec.domain_determinism', (2,), FAILED)
    assert 'domain' in detail(report, 'spec.domain_determinism', 2)
    # The outputs are defined wherever the domain holds.
    assert all_equal(report, 'spec.determinism', (2,), PROVEN)
    assert all_equal(report, 'conformance', (2,), MISSING)
    assert_not_accepted(rc, report)


def test_empty_domain_fails(fx):
    add(fx, SPEC, "  always_comb never: assume (in_i != in_i);")
    rc, report = fx.prove(widths='2')
    assert all_equal(report, 'spec.domain', (2,), FAILED)
    assert 'empty' in detail(report, 'spec.domain', 2)
    assert all_equal(report, 'conformance', (2,), MISSING)
    assert_not_accepted(rc, report)


@pytest.mark.parametrize('inner', [False, True])
def test_domain_of_a_property_spec_on_outputs_fails(fx, inner):
    # An assumption on an output of the DUT would constrain the DUT, not its environment,
    # whether the spec states it or an instance inside it.
    if inner:
        add(fx, PROPS, '  fixture_busy i_busy (.e_i(empty_o));')
        (fx.root / PROPS).write_text((fx.root / PROPS).read_text() + '''
module fixture_busy (input logic e_i);
  always_comb busy: assume (!e_i);
endmodule
''')
    else:
        add(fx, PROPS, '  always_comb busy: assume (!empty_o);')
    fx.edit_scope(lambda s: s.update(spec_kind='properties'))
    rc, report = fx.prove(widths='2', spec='fixture_lzc_props')
    assert all_equal(report, 'spec.domain', (2,), FAILED)
    assert 'output of the DUT' in detail(report, 'spec.domain', 2)
    assert all_equal(report, 'conformance', (2,), MISSING)
    assert_not_accepted(rc, report)


# Assumptions in the DUT are obligations, those inside the spec its domain ---------------

def test_assumption_in_the_dut_is_an_obligation(fx):
    add(fx, DUT, NONZERO)
    rc, report = fx.prove(widths='2')
    # Conformance does not depend on it, and composition finds it violated.
    assert all_equal(report, 'conformance', (2,), PROVEN)
    assert all_equal(report, 'composition', (2,), FAILED)
    assert 'i_dut.nonzero' in detail(report, 'composition', 2)
    assert_not_accepted(rc, report)


def test_assumption_in_the_dut_holds_in_the_domain_of_the_spec(fx):
    add(fx, DUT, NONZERO)
    add(fx, SPEC, NONZERO)
    rc, report = fx.prove(widths='2')
    assert all_equal(report, 'composition', (2,), PROVEN)


def test_assumption_of_an_instance_inside_the_spec_is_part_of_its_domain(fx):
    # The DUT is wrong for an all-zero input only, and the spec uses a module whose domain
    # excludes zero: that domain is part of the domain of the spec.
    fx.mutate(DUT, 'assign empty_o = ~|in_i;', "assign empty_o = 1'b0;")
    fx.mutate(SPEC, '  always_comb begin\n    logic found;',
              '  fixture_nonzero #(.Width(Width)) i_nonzero (.v_i(in_i));\n\n'
              '  always_comb begin\n    logic found;')
    (fx.root / SPEC).write_text((fx.root / SPEC).read_text() + '''
module fixture_nonzero #(parameter int unsigned Width = 4) (input logic [Width-1:0] v_i);
  always_comb nested: assume (v_i != '0);
endmodule
''')
    rc, report = fx.prove(widths='2')
    for ob in ('spec.domain', 'conformance'):
        assert all_equal(report, ob, (2,), PROVEN)


# Supported properties -------------------------------------------------------------------

@pytest.mark.parametrize('text, problem', [
    ("  always_comb cover (in_i == '0);", 'flavor'),
    ('  assert property (@(posedge in_i[0]) in_i[0]);', 'clocked'),
])
def test_unsupported_property_is_rejected(fx, text, problem):
    add(fx, SPEC, text)
    rc, report = fx.prove(widths='2')
    assert all_equal(report, 'fragment', (2,), UNSUPPORTED)
    assert problem in detail(report, 'fragment', 2)
    assert all_equal(report, 'conformance', (2,), MISSING)
    assert_not_accepted(rc, report)



# Initial properties are parameter checks ------------------------------------------------
# The slang frontend refuses an initial property that reads a signal, so its condition is a
# constant, which the single step checks like any other property. Jasper ignores initial
# blocks: the parameter values are those of the scope, which a person reviews like the spec.

@pytest.mark.parametrize('path', [SPEC, DUT])
def test_initial_property_that_holds_is_accepted(fx, path):
    add(fx, path, '  initial width_ok: assert (Width > 0);')
    rc, report = fx.prove(widths='2')
    assert all_equal(report, 'fragment', (2,), PROVEN)
    assert rc == 0
    assert report['claim'] == VERIFIED


@pytest.mark.yosys_only
def test_initial_property_that_fails_fails_its_obligation(fx):
    # A parameter check of the DUT is a property inside it, which composition proves.
    add(fx, DUT, '  initial width_ok: assert (Width > 2);')
    rc, report = fx.prove(widths='2,3')
    assert all_equal(report, 'fragment', (2, 3), PROVEN)
    assert all_equal(report, 'composition', (2,), FAILED)
    assert all_equal(report, 'composition', (3,), PROVEN)
    assert_not_accepted(rc, report)


@pytest.mark.yosys_only
def test_initial_property_reading_a_signal_is_an_error(fx):
    # The yosys backend cannot build its netlists.
    add(fx, SPEC, '  initial assert (in_i[0]);')
    rc, report = fx.prove(widths='2')
    assert all_equal(report, 'spec.determinism', (2,), ERROR)
    assert_not_accepted(rc, report)


def test_temporal_property_in_a_combinational_spec_is_unsupported(fx):
    # The frontend reads temporal operators, but a combinational IP has no clock.
    add(fx, SPEC, '  assert property (@(posedge in_i[0]) in_i[0] |=> in_i[0]);')
    rc, report = fx.prove(widths='2')
    assert all_equal(report, 'fragment', (2,), UNSUPPORTED)
    assert 'clocked' in detail(report, 'fragment', 2)
    assert_not_accepted(rc, report)

