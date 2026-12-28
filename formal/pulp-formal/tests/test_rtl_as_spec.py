# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""End-to-end tests of the gate on the fixture IP declared to be its own spec.

An RTL-as-spec IP is only checked to be a valid spec. It is never reported as verified,
not even in part, and only an explicit `spec_kind: rtl` makes an IP its own spec.
"""

from conftest import all_equal
from pulp_formal.report import (ERROR, FAILED, MISSING, PARTIALLY_VERIFIED, PROVEN,
                                RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS, UNSUPPORTED, UNVERIFIED,
                                VERIFIED_FOR_DECLARED_CONFIGURATIONS)

ALL_WIDTHS = range(1, 9)
OBLIGATIONS = ('fragment', 'spec.domain_determinism', 'spec.determinism', 'spec.domain')


def prove(fx, widths=None, spec=None):
    fx.edit_scope(lambda s: s.update(spec_kind='rtl'))
    return fx.prove(widths, spec=spec)


def assert_not_accepted(rc, report):
    assert rc != 0
    assert report['claim'] not in (VERIFIED_FOR_DECLARED_CONFIGURATIONS,
                                   RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS)


def test_valid_rtl_spec_is_accepted_but_not_verified(fx):
    rc, report = prove(fx)
    assert rc == 0
    assert report['claim'] == RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS
    assert report['spec'] == {'module': 'fixture_lzc', 'kind': 'rtl'}
    for ob in OBLIGATIONS:
        assert all_equal(report, ob, ALL_WIDTHS, PROVEN)
    # Nothing is proven against the RTL.
    assert {o['obligation'] for o in report['obligations'] if 'config' in o} == set(OBLIGATIONS)


def test_rtl_spec_with_undefined_output_is_not_even_partially_verified(fx):
    fx.mutate('rtl/fixture_lzc.sv', 'assign empty_o = ~|in_i;', "assign empty_o = 1'bx;")
    rc, report = prove(fx, widths='1,2')
    assert all_equal(report, 'spec.determinism', (1,), PROVEN)
    assert all_equal(report, 'spec.determinism', (2,), FAILED)
    # An executable spec would be PARTIALLY_VERIFIED here.
    assert report['claim'] == UNVERIFIED
    assert_not_accepted(rc, report)


def test_failing_assertion_does_not_hide_an_undefined_output(fx):
    # The assertion is not part of the domain: the output is still undefined where it fails.
    fx.mutate('rtl/fixture_lzc.sv', 'assign empty_o = ~|in_i;',
              "assign empty_o = 1'bx;\n    always_comb never: assert (1'b0);")
    rc, report = prove(fx, widths='2')
    assert all_equal(report, 'spec.determinism', (2,), FAILED)
    assert_not_accepted(rc, report)


def test_stateful_rtl_spec_is_unsupported(fx):
    fx.mutate('rtl/fixture_lzc.sv', 'assign empty_o = ~|in_i;',
              'logic q;\n    always_latch if (in_i[0]) q = in_i[1];\n'
              '    assign empty_o = ~|in_i | q;')
    rc, report = prove(fx, widths='2')
    assert all_equal(report, 'fragment', (2,), UNSUPPORTED)
    assert_not_accepted(rc, report)


def test_rtl_spec_cannot_name_another_spec_module(fx):
    rc, report = prove(fx, spec='fixture_lzc_spec')
    assert report['obligations'][0]['status'] == ERROR
    assert 'its own spec' in report['obligations'][0]['detail']
    assert_not_accepted(rc, report)


def test_missing_spec_does_not_make_the_rtl_its_own_spec(fx):
    # With the default kind of spec, an IP without a spec is an error, never its own spec.
    fx.flist.write_text(fx.flist.read_text().replace('spec/fixture_lzc_spec.sv\n', ''))
    rc, report = fx.prove(widths='2')
    assert report['spec'] == {'module': 'fixture_lzc_spec', 'kind': 'executable'}
    assert all_equal(report, 'interface', (2,), ERROR)
    assert all_equal(report, 'conformance', (2,), MISSING)
    assert report['claim'] not in (PARTIALLY_VERIFIED, RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS)
    assert_not_accepted(rc, report)

