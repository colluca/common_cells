# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""End-to-end tests of composition, on the fixture IP fixture_pick_pair, which instantiates
fixture_pick twice.

The spec of fixture_pick has a domain: its select must be within its data. fixture_pick_pair
keeps the select of its upper instance within the data, and masks the output of that
instance where it would not be. Without that, its outputs are still correct, but it relies on
fixture_pick outside its domain: composition must find that, as a DUT with a separate spec
must work on the whole domain of its spec. An RTL-as-spec DUT takes the domains of its
instances into its own instead.
"""

from pulp_formal import bind
from pulp_formal.report import FAILED, MISSING, PROVEN, RTL_AS_SPEC, VERIFIED

WIDTHS = (2, 3, 4)
PAIR = 'rtl/fixture_pick_pair.sv'
CHILD_SPEC = 'spec/fixture_pick_spec.sv'
# The upper instance then gets a select past the end of the data, for widths 2 and 3; for
# width 4, the select wraps around to 0.
UNCLAMPED = ("  assign sel_hi = hi_valid ? sel_i + 2'd1 : 2'd0;",
             "  assign sel_hi = sel_i + 2'd1;")
OWN_DOMAIN = ('\nendmodule', '\n  always_comb legal_sel: assume (sel_i < Width);\n\nendmodule')
LAST_SEL = ('\nendmodule', '\n  always_comb last_sel: assume (sel_i == Width - 1);\n\nendmodule')


def statuses(report, obligation):
    found = {o['config']: o['status'] for o in report['obligations']
             if o.get('obligation') == obligation}
    return {w: found['Width={}'.format(w)] for w in WIDTHS}


def detail(report, obligation, width):
    [o] = [o for o in report['obligations'] if o['id'] == 'Width={}:{}'.format(
        width, obligation)]
    return o['detail']


def test_composed_design_is_verified(pick):
    rc, report = pick.prove()
    assert rc == 0
    assert report['claim'] == VERIFIED
    assert statuses(report, 'composition') == dict.fromkeys(WIDTHS, PROVEN)
    assert 'fixture_pick_spec (properties) to fixture_pick' in detail(report, 'composition', 2)
    binds = (pick.builddir / 'fixture_pick_pair' / 'Width-2' / 'bind' / bind.SOURCE)
    assert ('bind fixture_pick fixture_pick_spec #(.Width(Width)) i_pf_spec '
            '(.d_i(d_i), .sel_i(sel_i), .z_o(z_o));'
            in binds.read_text())


def test_instance_used_outside_its_domain_fails_composition(pick):
    pick.mutate(PAIR, *UNCLAMPED)
    rc, report = pick.prove()
    assert statuses(report, 'composition') == {2: FAILED, 3: FAILED, 4: PROVEN}
    assert 'i_dut.i_hi.i_pf_spec.legal_sel' in detail(report, 'composition', 3)
    # The outputs are correct: only composition finds the problem.
    assert statuses(report, 'conformance') == dict.fromkeys(WIDTHS, PROVEN)
    assert rc != 0 and report['claim'] != VERIFIED


def test_domain_of_an_executable_spec_is_checked_too(pick):
    # An executable spec is connected to the inputs of the instance only, and contributes
    # its domain.
    (pick.root / CHILD_SPEC).write_text('''
module fixture_pick_spec #(parameter int unsigned Width = 3) (
  input logic [Width-1:0] d_i, input logic [1:0] sel_i, output logic z_o);
  always_comb legal_sel: assume (sel_i < Width);
  assign z_o = d_i[sel_i];
endmodule
''')
    pick.mutate(PAIR, *UNCLAMPED)
    rc, report = pick.prove()
    assert statuses(report, 'composition') == {2: FAILED, 3: FAILED, 4: PROVEN}
    assert 'fixture_pick_spec (executable) to fixture_pick' in detail(report, 'composition', 2)
    binds = (pick.builddir / 'fixture_pick_pair' / 'Width-2' / 'bind' / bind.SOURCE)
    assert ('bind fixture_pick fixture_pick_spec #(.Width(Width)) i_pf_spec '
            '(.d_i(d_i), .sel_i(sel_i));' in binds.read_text())


def test_assumption_in_the_rtl_of_an_instance_is_an_obligation(pick):
    # Without a spec, the RTL of fixture_pick states its own domain: an obligation too.
    pick.flist.write_text(pick.flist.read_text().replace(CHILD_SPEC + '\n', ''))
    pick.mutate('rtl/fixture_pick.sv', *OWN_DOMAIN)
    pick.mutate(PAIR, *UNCLAMPED)
    rc, report = pick.prove()
    assert statuses(report, 'composition') == {2: FAILED, 3: FAILED, 4: PROVEN}
    assert 'i_dut.i_hi.legal_sel' in detail(report, 'composition', 2)
    assert 'none, as no submodule' in detail(report, 'composition', 2)


def test_domain_of_an_rtl_as_spec_dut_includes_those_of_its_instances(pick):
    pick.edit_scope(lambda s: s.update(spec_kind='rtl'))
    # The domain of i_lo keeps the select within the data, so the RTL is a valid spec
    # without a domain of its own.
    rc, report = pick.prove()
    assert rc == 0
    assert report['claim'] == RTL_AS_SPEC
    for ob in ('spec.determinism', 'spec.domain', 'composition'):
        assert statuses(report, ob) == dict.fromkeys(WIDTHS, PROVEN)
    # An instance given a select outside its domain narrows the domain, and fails nothing.
    pick.mutate(PAIR, *UNCLAMPED)
    rc, report = pick.prove()
    assert rc == 0
    assert report['claim'] == RTL_AS_SPEC
    # The checks of the spec see the domains of its instances: with the select at the end of
    # the data, no input is in that of the upper instance, but where the select wraps around.
    pick.mutate(PAIR, *LAST_SEL)
    rc, report = pick.prove()
    assert statuses(report, 'spec.domain') == {2: FAILED, 3: FAILED, 4: PROVEN}
    assert rc != 0 and report['claim'] != RTL_AS_SPEC


def test_instance_spec_alone_is_verified(pick):
    pick.edit_scope(lambda s: s.update(spec_kind='properties'))
    rc, report = pick.prove(dut='fixture_pick')
    assert rc == 0
    assert report['claim'] == VERIFIED
    assert 'nothing to prove' in detail(report, 'composition', 2)


def test_spec_without_its_domain_fails_determinism(pick):
    pick.mutate('spec/fixture_pick_pair_spec.sv',
                '  always_comb legal_sel: assume (sel_i < Width);\n', '')
    rc, report = pick.prove()
    # d_i[sel_i] is undefined for a select past the end of d_i.
    assert statuses(report, 'spec.determinism') == {2: FAILED, 3: FAILED, 4: PROVEN}
    assert statuses(report, 'composition') == {2: MISSING, 3: MISSING, 4: PROVEN}
