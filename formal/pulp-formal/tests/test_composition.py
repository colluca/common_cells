# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""End-to-end tests of composite specs, on the fixture IP fixture_pick_pair, which instantiates
fixture_pick twice.

The spec of fixture_pick has a domain: its select must be within its data. A spec that uses
fixture_pick inherits that domain, on the signals that it connects to it, without stating it
again. This holds if the spec instantiates the spec of fixture_pick, or its RTL, to which its spec
is then bound, and if the RTL of fixture_pick_pair is its own spec. The domain of a DUT with a
separate spec is that of its spec alone, however the DUT uses its instances.
"""

import pytest

from pulp_formal import bind
from pulp_formal.report import (FAILED, PROVEN, RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS,
                                VERIFIED_FOR_DECLARED_CONFIGURATIONS)

WIDTHS = (2, 3, 4)
PAIR = 'rtl/fixture_pick_pair.sv'
PAIR_SPEC = 'spec/fixture_pick_pair_spec.sv'
CHILD_SPEC = 'spec/fixture_pick_spec.sv'
# The upper instance then gets a select past the end of the data, for widths 2 and 3; for
# width 4, the select wraps around to 0.
UNCLAMPED = ("  assign sel_hi = hi_valid ? sel_i + 2'd1 : 2'd0;",
             "  assign sel_hi = sel_i + 2'd1;")
LAST_SEL = ('\nendmodule', '\n  always_comb last_sel: assume (sel_i == Width - 1);\n\nendmodule')

PORTS = '''#(parameter int unsigned Width = 3) (
  input  logic [Width-1:0] d_i,
  input  logic [1:0]       sel_i,
  output logic [1:0]       z_o
);
'''
# States only that the select does not wrap around: that it is within the data comes from the
# domain of `child`, fixture_pick or its spec.
COMPOSITE_SPEC = 'module fixture_pick_pair_spec ' + PORTS + '''
  always_comb no_wrap: assume (sel_i != 2'd3);
  {child} #(.Width(Width)) i_lo (.d_i(d_i), .sel_i(sel_i), .z_o(z_o[0]));
  {child} #(.Width(Width)) i_hi (.d_i(d_i), .sel_i(sel_i + 2'd1), .z_o(z_o[1]));
endmodule
'''
# Has no instances, so what is inherited can only come from the spec. It is wrong outside the
# domain of COMPOSITE_SPEC, and, with a `fault`, at the last select inside it.
FLAT_DUT = 'module fixture_pick_pair ' + PORTS + '''
  assign z_o[0] = d_i[sel_i];
  assign z_o[1] = (int'(sel_i) + 1 < Width) ? d_i[sel_i + 2'd1]{fault} : !d_i[0];
endmodule
'''
FAULT = " ^ (int'(sel_i) + 2 == Width)"
EXECUTABLE_CHILD_SPEC = '''
module fixture_pick_spec #(parameter int unsigned Width = 3) (
  input logic [Width-1:0] d_i, input logic [1:0] sel_i, output logic z_o);
  always_comb legal_sel: assume (sel_i < Width);
  assign z_o = d_i[sel_i];
endmodule
'''


def statuses(report, obligation):
    found = {o['config']: o['status'] for o in report['obligations']
             if o.get('obligation') == obligation}
    return {w: found['Width={}'.format(w)] for w in WIDTHS}


def detail(report, obligation, width):
    [o] = [o for o in report['obligations'] if o['id'] == 'Width={}:{}'.format(
        width, obligation)]
    return o['detail']


def binds(pick):
    return (pick.builddir / pick.dut / 'Width-2' / 'bind' / bind.SOURCE).read_text()


# Separate specs -------------------------------------------------------------------------

@pytest.mark.parametrize('child', ['fixture_pick_spec', 'fixture_pick'])
def test_composite_spec_inherits_the_domains_of_its_instances(pick, child):
    # The spec of an instance is instantiated itself, or bound to the RTL that is.
    if child == 'fixture_pick_spec':
        (pick.root / CHILD_SPEC).write_text(EXECUTABLE_CHILD_SPEC)
    (pick.root / PAIR_SPEC).write_text(COMPOSITE_SPEC.format(child=child))
    (pick.root / PAIR).write_text(FLAT_DUT.format(fault=''))
    rc, report = pick.prove()
    assert rc == 0
    assert report['claim'] == VERIFIED_FOR_DECLARED_CONFIGURATIONS
    bound = child == 'fixture_pick'
    assert ('bind fixture_pick fixture_pick_spec' in binds(pick)) == bound
    assert ('fixture_pick_spec (bound to fixture_pick)' in detail(
        report, 'spec.domain', 2)) == bound
    # The inherited domain excludes no more than it should.
    (pick.root / PAIR).write_text(FLAT_DUT.format(fault=FAULT))
    rc, report = pick.prove()
    assert rc != 0
    assert statuses(report, 'conformance') == dict.fromkeys(WIDTHS, FAILED)
    # Without the domain of the instances, a select past the end of the data is legal, and the
    # output is undefined there.
    (pick.root / PAIR).write_text(FLAT_DUT.format(fault=''))
    text = (pick.root / CHILD_SPEC).read_text()
    (pick.root / CHILD_SPEC).write_text(text.replace('assume (sel_i < Width)', "assume (1'b1)"))
    rc, report = pick.prove()
    assert rc != 0
    assert statuses(report, 'spec.determinism') == {2: FAILED, 3: FAILED, 4: PROVEN}


def test_instance_used_outside_its_domain_is_no_failure_of_the_dut(pick):
    # Only the outputs of the DUT count, and they are correct: it does not use the output of the
    # upper instance where its select is past the end of the data.
    pick.mutate(PAIR, *UNCLAMPED)
    rc, report = pick.prove()
    assert rc == 0
    assert report['claim'] == VERIFIED_FOR_DECLARED_CONFIGURATIONS


def test_spec_without_its_domain_fails_determinism(pick):
    # The instances of the DUT have the missing domain, but the domain is that of the spec.
    pick.mutate(PAIR_SPEC, '  always_comb legal_sel: assume (sel_i < Width);\n', '')
    rc, report = pick.prove()
    # d_i[sel_i] is undefined for a select past the end of d_i.
    assert rc != 0
    assert statuses(report, 'spec.determinism') == {2: FAILED, 3: FAILED, 4: PROVEN}


# RTL as spec ----------------------------------------------------------------------------

def test_rtl_as_spec_inherits_the_domains_of_its_instances(pick):
    # The RTL states no domain. That of i_lo keeps the select within the data.
    pick.edit_scope(lambda s: s.update(spec_kind='rtl'))
    rc, report = pick.prove()
    assert rc == 0
    assert report['claim'] == RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS
    assert ('bind fixture_pick fixture_pick_spec #(.Width(Width)) i_pf_spec '
            '(.d_i(d_i), .sel_i(sel_i), .z_o(z_o));' in binds(pick))
    # An instance given a select outside its domain narrows the domain, and fails nothing.
    pick.mutate(PAIR, *UNCLAMPED)
    rc, report = pick.prove()
    assert rc == 0
    assert report['claim'] == RTL_AS_SPEC_FOR_DECLARED_CONFIGURATIONS
    # The domain is the intersection of all: with the select at the end of the data, no input is
    # in that of the upper instance, but where the select wraps around.
    pick.mutate(PAIR, *LAST_SEL)
    rc, report = pick.prove()
    assert statuses(report, 'spec.domain') == {2: FAILED, 3: FAILED, 4: PROVEN}
    assert rc != 0


def test_rtl_as_spec_without_the_specs_of_its_instances_has_no_domain(pick):
    pick.edit_scope(lambda s: s.update(spec_kind='rtl'))
    pick.flist.write_text(pick.flist.read_text().replace(CHILD_SPEC + '\n', ''))
    rc, report = pick.prove()
    assert rc != 0
    assert statuses(report, 'spec.determinism') == {2: FAILED, 3: FAILED, 4: PROVEN}


def test_domain_is_inherited_through_the_hierarchy(pick):
    # fixture_pick is two levels below, and gets the inverted select.
    (pick.root / 'rtl' / 'top.sv').write_text('module fixture_pick_top ' + PORTS + '''
  always_comb first: assume (sel_i == 2'd0);
  fixture_pick_pair #(.Width(Width)) i_pair (.d_i(d_i), .sel_i(~sel_i), .z_o(z_o));
endmodule
''')
    # The spec of fixture_pick_pair would bring the same domain.
    pick.flist.write_text(pick.flist.read_text().replace(PAIR_SPEC, 'rtl/top.sv'))
    pick.edit_scope(lambda s: s.update(spec_kind='rtl'))
    rc, report = pick.prove(dut='fixture_pick_top')
    # The select of fixture_pick is then 3, which only a width of 4 allows.
    assert rc != 0
    assert statuses(report, 'spec.domain') == {2: FAILED, 3: FAILED, 4: PROVEN}
