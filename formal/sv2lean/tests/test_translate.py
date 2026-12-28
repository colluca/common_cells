# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Unit tests of the translator: SV sizing and signedness, ranges and their obligations,
procedural code, instances, objectives, determinism, and the constructs it must refuse, each
with a source location."""

import json
import re

import pytest

from conftest import REPO, translate
from sv2lean import cli, objectives
from sv2lean.diagnostics import INPUT, INVALID, UNSUPPORTED, TranslationError

GRAY = [REPO / 'src' / 'cc_binary_to_gray.sv',
        REPO / 'formal' / 'specs' / 'cc_binary_to_gray' / 'cc_binary_to_gray_spec.sv']


def text_of(tmp_path, sv, top, **kw):
    tr, _, _ = translate(tmp_path, {'t.sv': sv}, [top], **kw)
    return tr.module(top, None).text


def refused(tmp_path, sv, top, kind=UNSUPPORTED, **kw):
    with pytest.raises(TranslationError) as e:
        translate(tmp_path, {'t.sv': sv}, [top], **kw)
    assert e.value.kind == kind, str(e.value)
    assert e.value.loc is None or e.value.loc.line >= 1
    return str(e.value)


# Sizing -------------------------------------------------------------------------------------

def test_addition_keeps_the_carry_of_a_wider_target(tmp_path):
    t = text_of(tmp_path, '''
module t #(parameter int unsigned W = 8) (
  input logic [W-1:0] a, input logic [W-1:0] b, output logic [W:0] s);
  assign s = a + b;
endmodule''', 't')
    # Operands extended to the context max(W, W+1) before the addition, then truncated.
    assert 'Op.resize (W_s p) (Op.add (Op.resize (max (W_a p) (W_s p)) i.a) ' \
           '(Op.resize (max (W_a p) (W_s p)) i.b))' in t


def test_a_signed_operand_is_sign_extended_in_a_signed_expression(tmp_path):
    t = text_of(tmp_path, '''
module t (input logic signed [3:0] a, output logic signed [7:0] b);
  assign b = a;
endmodule''', 't')
    assert 'Op.sresize 8 i.a' in t


def test_a_signed_operand_is_zero_extended_in_an_unsigned_expression(tmp_path):
    t = text_of(tmp_path, '''
module t (input logic signed [3:0] a, input logic [3:0] u, output logic [7:0] y);
  assign y = a + u;
endmodule''', 't')
    assert 'Op.add (Op.resize 8 i.a) (Op.resize 8 i.u)' in t
    assert 'Op.sresize' not in t


def test_comparisons_take_the_signedness_of_both_operands(tmp_path):
    t = text_of(tmp_path, '''
module t (input int x, input int y, input int unsigned u, output logic s, output logic v);
  assign s = x < y;
  assign v = x < u;
endmodule''', 't')
    assert 'Op.slt i.x i.y' in t
    assert 'Op.ult i.x i.u' in t


def test_unbased_unsized_literals_fill_their_context(tmp_path):
    t = text_of(tmp_path, '''
module t #(parameter int unsigned W = 4) (input logic [W-1:0] a, output logic f);
  assign f = a == '1;
endmodule''', 't')
    assert 'Op.eq i.a (Op.const (W_a p) (2 ^ (W_a p) - 1))' in t


def test_ranges_with_literal_bounds_have_numeric_widths(tmp_path):
    t = text_of(tmp_path, '''
module t (input logic [7:0] a, input logic [0:3] b, output logic [8:0] s);
  assign s = {a, 1'b0};
endmodule''', 't')
    assert 'BitVec 8' in t and 'BitVec 4' in t and 'Op.concat i.a (Op.const 1 0)' in t


def test_logical_operators_reduce_their_operands(tmp_path):
    t = text_of(tmp_path, '''
module t (input logic [3:0] a, input logic b, output logic y);
  assign y = a && !b;
endmodule''', 't')
    assert 'Op.and (Op.not (Op.eq i.a (Op.const 4 0))) (Op.not i.b)' in t


# Ranges and obligations ---------------------------------------------------------------------

def test_cc_binary_to_gray_part_select_and_its_obligation(tmp_path):
    tr, man, _ = translate(tmp_path, {}, ['cc_binary_to_gray'], files=GRAY)
    t = tr.module('cc_binary_to_gray', None).text
    assert 'Op.slice 1 (W_a_ext_sel p) a_ext' in t
    assert 'partSelectOk p.Width 0#32 p.Width 1#32' in t
    [m] = [m for m in man['modules'] if m['name'] == 'cc_binary_to_gray']
    assert m['parameters'] == [{'name': 'Width', 'lean_field': 'Width',
                                'sv_type': 'int unsigned', 'lean_type': 'BitVec 32'}]


def test_spec_loop_is_a_fold_with_a_static_count_and_definedness(tmp_path):
    tr, man, _ = translate(tmp_path, {}, ['cc_binary_to_gray_spec'], files=GRAY)
    t = tr.module('cc_binary_to_gray_spec', None).text
    # The loop's count comes from its bounds, never from a default width.
    assert 'Op.forDownCount (msb_a_i p)' in t
    assert '(Op.forDown (count_k p) (mirrored, c.z_o) fun (k : BitVec 32) ' \
           '(s : BitVec 1 × BitVec (W_a_i p)) =>' in t
    # Every dynamic read has a definedness obligation, for every iteration.
    assert "∀ k' : Nat, k' < count_k p → inRange (W_a_i p) 32 true (BitVec.ofNat 32 k')" in t
    # z_o is read (by the bit write) before the block assigns it: a choice.
    [m] = [m for m in man['modules'] if m['name'] == 'cc_binary_to_gray_spec']
    assert [c['lean'] for c in m['choices']] == ['z_o']
    [prop] = m['properties']
    assert prop['label'] == 'legal_width' and prop['static'] and prop['flavor'] == 'assume'


def test_if_without_else_keeps_the_previous_value_as_a_choice(tmp_path):
    t = text_of(tmp_path, '''
module t (input logic en, input logic d, output logic q);
  always_comb begin
    if (en) q = d;
  end
endmodule''', 't')
    assert 'Op.mux i.en i.d c.q' in t


def test_static_bit_select_is_a_slice_with_its_obligation(tmp_path):
    t = text_of(tmp_path, '''
module t (input logic [7:0] a, output logic y);
  assign y = a[3];
endmodule''', 't')
    assert 'Op.slice 3 1 i.a' in t
    assert 'partSelectOk 7#32 0#32 3#32 3#32' in t


def test_part_select_offsets_are_from_the_declared_lsb(tmp_path):
    t = text_of(tmp_path, '''
module t (input logic [7:4] a, output logic [1:0] y);
  assign y = a[6:5];
endmodule''', 't')
    assert 'Op.slice 1 2 i.a' in t
    assert 'partSelectOk 7#32 4#32 6#32 5#32' in t


# Instances and objectives -------------------------------------------------------------------

TOP = '''
module pf_conformance #(
  parameter int unsigned Width = 1
) (
  input logic [Width-1:0] in_a_i
);
  logic [Width-1:0] dut_z_o;
  logic [Width-1:0] spec_z_o;
  cc_binary_to_gray #(.Width(Width)) i_dut (.a_i(in_a_i), .z_o(dut_z_o));
  cc_binary_to_gray_spec #(.Width(Width)) i_spec (.a_i(in_a_i), .z_o(spec_z_o));
  always_comb pf_equal_z_o: assert (dut_z_o == spec_z_o);
endmodule
'''
CONFORMANCE = {'top': 'pf_conformance', 'kind': 'prove', 'roles': [
    {'action': 'remove', 'flavor': 'assert', 'instance': 'i_dut'},
    {'action': 'remove', 'flavor': 'assume', 'instance': 'i_dut'}]}


def test_conformance_objective(tmp_path):
    tr, man, out = translate(tmp_path, {'top.sv': TOP}, [], specs=[CONFORMANCE], files=GRAY)
    text = (out / 'Gen' / 'pf_conformance.lean').read_text()
    assert 'def i_dut.params (p : Params) : Gen.cc_binary_to_gray.Params :=\n  { Width := p.Width }' \
        in text
    # The spec's parameter-only assumption is a premise on the parameters; the assertion is
    # the conclusion for every input and every choice.
    assert ('def prove_objective : Prop :=\n  ∀ p : Params,\n    prop.i_spec.legal_width p = 1#1 →\n'
            '    wf p ∧\n    ∀ (i : Inputs p) (c : Choices p),\n'
            '      prop.pf_equal_z_o p i c = 1#1') in text
    assert 'staticSatisfiable' not in text
    [obj] = man['objectives']
    assert obj['lean']['objective'] == 'Gen.pf_conformance.prove_objective'
    assert [a['label'] for a in obj['static_assumptions']] == ['legal_width']
    assert [a['label'] for a in obj['assertions']] == ['pf_equal_z_o']
    # The choice of the spec instance is an input of the harness, named by its path.
    [m] = [m for m in man['modules'] if m['name'] == 'pf_conformance']
    assert [c['lean'] for c in m['choices']] == ['i_spec__z_o']


def test_roles_turn_an_instance_assumption_into_an_assertion(tmp_path):
    spec = {'top': 'pf_conformance', 'kind': 'prove', 'roles': [
        {'action': 'remove', 'flavor': 'assert', 'instance': ''},
        {'action': 'to_assert', 'flavor': 'assume', 'instance': 'i_spec'}]}
    _, man, _ = translate(tmp_path, {'top.sv': TOP}, [], specs=[spec], files=GRAY)
    [obj] = man['objectives']
    assert obj['static_assumptions'] == [] and obj['assertions'] == []
    assert [a['label'] for a in obj['static_assertions']] == ['legal_width']


COVER_TOP = TOP.replace('always_comb pf_equal_z_o: assert (dut_z_o == spec_z_o);',
                        "always_comb pf_domain_not_empty: cover (1'b1);")
NO_ASSERTS = [{'action': 'remove', 'flavor': 'assert', 'instance': ''}]


def test_cover_objective_quantifies_parameters_universally(tmp_path):
    spec = {'top': 'pf_conformance', 'kind': 'cover', 'roles': NO_ASSERTS}
    _, _, out = translate(tmp_path, {'top.sv': COVER_TOP}, [], specs=[spec], files=GRAY)
    text = (out / 'Gen' / 'pf_conformance.lean').read_text()
    assert ('def cover_objective : Prop :=\n'
            '  ∀ p : Params,\n    prop.i_spec.legal_width p = 1#1 →\n    wf p ∧\n'
            '    ∃ (i : Inputs p) (c : Choices p),\n      prop.pf_domain_not_empty p i c = 1#1'
            ) in text


def test_witness_objective_quantifies_parameters_existentially(tmp_path):
    """A witness and a cover on the same top: each is named after its kind."""
    specs = [{'top': 'pf_conformance', 'kind': 'cover', 'roles': NO_ASSERTS},
             {'top': 'pf_conformance', 'kind': 'witness', 'roles': NO_ASSERTS}]
    _, man, out = translate(tmp_path, {'top.sv': COVER_TOP}, [], specs=specs, files=GRAY)
    text = (out / 'Gen' / 'pf_conformance.lean').read_text()
    assert 'def cover_objective : Prop :=' in text
    assert ('def witness_objective : Prop :=\n'
            '  ∃ p : Params,\n    prop.i_spec.legal_width p = 1#1 ∧\n    wf p ∧\n'
            '    ∃ (i : Inputs p) (c : Choices p),\n      prop.pf_domain_not_empty p i c = 1#1'
            ) in text
    assert [(o['kind'], o['lean']['objective']) for o in man['objectives']] == [
        ('cover', 'Gen.pf_conformance.cover_objective'),
        ('witness', 'Gen.pf_conformance.witness_objective')]
    [_, witness] = man['objectives']
    assert [c['label'] for c in witness['covers']] == ['pf_domain_not_empty']


def test_a_witness_without_a_cover_is_refused(tmp_path):
    spec = dict(CONFORMANCE, kind='witness')
    with pytest.raises(TranslationError, match='witness objective of pf_conformance: needs covers'):
        translate(tmp_path, {'top.sv': TOP}, [], specs=[spec], files=GRAY)


def test_two_objectives_of_one_kind_on_one_top_are_refused(tmp_path):
    with pytest.raises(TranslationError, match='two prove objectives') as e:
        translate(tmp_path, {'top.sv': TOP}, [], specs=[CONFORMANCE, CONFORMANCE], files=GRAY)
    assert e.value.kind == INPUT


def _read(tmp_path, specs):
    """Write the objectives `specs` to a file and read them back with `objectives.read`."""
    path = tmp_path / 'objectives.json'
    path.write_text(json.dumps(specs))
    return objectives.read(path)


@pytest.mark.parametrize('spec, why', [
    ({'top': 'pf_conformance'}, "must contain ['kind']"),
    ({'top': 'pf_conformance', 'kind': 'proof'}, 'kind must be one of'),
    ({'top': 'pf_conformance', 'kind': 'prove', 'extra': 1}, 'must not contain'),
    ({'top': 'pf_conformance', 'kind': 'prove',
      'roles': [{'action': 'remove', 'flavor': 'cover', 'instance': ''}]}, 'flavor must be one of'),
    ({'top': 'pf_conformance', 'kind': 'prove',
      'roles': [{'action': 'remove', 'flavor': 'assert', 'instance': 'i_dut.'}]}, 'must match pattern'),
])
def test_an_objective_that_does_not_match_the_schema_is_refused(tmp_path, spec, why):
    with pytest.raises(TranslationError, match=re.escape(why)) as e:
        _read(tmp_path, [spec])
    assert e.value.kind == INPUT
    assert str(e.value).startswith('input: objectives[0]')


def test_omitted_roles_default_to_none(tmp_path):
    assert _read(tmp_path, [{'top': 'pf_conformance', 'kind': 'prove'}])[0]['roles'] == []


def test_an_objectives_file_that_is_not_json_is_refused(tmp_path):
    path = tmp_path / 'objectives.json'
    path.write_text('[{')
    with pytest.raises(TranslationError, match='objectives file') as e:
        objectives.read(path)
    assert e.value.kind == INPUT


def test_a_cover_in_a_proof_objective_is_refused(tmp_path):
    top = TOP.replace('endmodule', "  always_comb c0: cover (1'b1);\nendmodule")
    with pytest.raises(TranslationError, match='cover c0 in a proof objective'):
        translate(tmp_path, {'top.sv': top}, [], specs=[CONFORMANCE], files=GRAY)


def test_an_independence_requirement_is_refused(tmp_path):
    spec = dict(CONFORMANCE, independent=['i_spec', 'out_'])
    with pytest.raises(TranslationError, match='independence'):
        translate(tmp_path, {'top.sv': TOP}, [], specs=[spec], files=GRAY)


# Determinism and the command line -----------------------------------------------------------

def test_output_is_reproducible_byte_for_byte(tmp_path):
    outs = []
    for n in (1, 2):
        _, _, out = translate(tmp_path, {'top.sv': TOP}, [], specs=[CONFORMANCE], files=GRAY,
                              out=tmp_path / 'out{}'.format(n))
        outs.append({str(p.relative_to(out)): p.read_bytes()
                     for p in sorted(out.rglob('*')) if p.is_file()})
    assert outs[0] == outs[1]
    assert 'manifest.json' in outs[0] and 'Gen/pf_conformance.lean' in outs[0]


def test_cli_translates_and_reports_failures_with_a_location(tmp_path):
    out = tmp_path / 'out'
    assert cli.main(['translate', '--top', 'cc_binary_to_gray', '--out', str(out), '-D',
                     'SYNTHESIS'] + sum([['--file', str(f)] for f in GRAY], [])) == 0
    man = json.loads((out / 'manifest.json').read_text())
    assert {f['path'].split('/')[-1] for f in man['inputs']['files']} == \
        {'cc_binary_to_gray.sv', 'cc_binary_to_gray_spec.sv'}
    assert man['semantics']['toolchain'] == 'leanprover/lean4:v4.35.0'
    bad = tmp_path / 'bad.sv'
    bad.write_text('module bad (input logic a, output logic y);\n  assign y = a * a;\nendmodule\n')
    assert cli.main(['translate', '--top', 'bad', '--file', str(bad), '--out', str(out)]) == 1
    [diag] = json.loads((out / 'diagnostics.json').read_text())
    assert diag['kind'] == UNSUPPORTED and diag['location'].endswith('bad.sv:2:14')


# Refused constructs -------------------------------------------------------------------------

@pytest.mark.parametrize('body,why', [
    ('always @(*) y = a;', 'module item AlwaysBlock'),
    ('assign y = a * a;', 'expression MultiplyExpression'),
    ("assign y = a ? 1'bx : 1'b0;", 'unknown bits'),
    ('always_comb begin case (a) 1\'b0: y = 1\'b1; default: y = 1\'b0; endcase end',
     'CaseStatement'),
    ('always_comb begin for (int i = 0; i < 4; i++) y = a; end', 'loop header'),
    ("logic [3:0] v; always_comb begin v[1:0] = 2'b01; v[3:2] = 2'b10; y = v[0]; end",
     'assignment target'),
])
def test_unsupported_constructs_are_refused_with_a_location(tmp_path, body, why):
    msg = refused(tmp_path, 'module t (input logic a, output logic y);\n  {}\nendmodule\n'.format(
        body), 't')
    assert why in msg and 't.sv:' in msg


def test_a_type_parameter_is_refused(tmp_path):
    msg = refused(tmp_path, 'module t #(parameter type T = logic) (input T a, output T y);\n'
                            '  assign y = a;\nendmodule\n', 't')
    assert 'type parameter' in msg


def test_a_concurrent_property_is_listed_and_refused_in_an_objective(tmp_path):
    sv = '''
module t (input logic clk_i, input logic a, output logic y);
  assign y = a;
  p0: assert property (@(posedge clk_i) a |-> y);
endmodule
module m (input logic clk_i, input logic a, output logic y);
  t i_t (.clk_i(clk_i), .a(a), .y(y));
endmodule'''
    tr, man, _ = translate(tmp_path, {'t.sv': sv}, ['m'])
    [listed] = [p for x in man['modules'] for p in x['untranslated_properties']]
    assert listed['label'] == 'p0'
    msg = refused(tmp_path, sv, 'm', specs=[{'top': 'm', 'kind': 'prove'}])
    assert 'concurrent property p0 of t' in msg


def test_a_dynamic_read_with_a_runtime_index_is_refused(tmp_path):
    msg = refused(tmp_path, '''
module t (input logic [7:0] a, input logic [2:0] s, output logic y);
  assign y = a[s];
endmodule''', 't')
    assert 'definedness obligation' in msg


def test_two_drivers_and_combinational_loops_are_invalid(tmp_path):
    assert 'two drivers' in refused(tmp_path, '''
module t (input logic a, output logic y);
  assign y = a;
  assign y = ~a;
endmodule''', 't', kind=INVALID)
    assert 'combinational loop' in refused(tmp_path, '''
module t (input logic a, output logic y);
  logic x;
  assign x = y & a;
  assign y = x;
endmodule''', 't', kind=INVALID)


def test_unknown_names_and_undriven_signals_are_refused(tmp_path):
    assert 'unknown name' in refused(tmp_path, '''
module t (input logic a, output logic y);
  assign y = a & b;
endmodule''', 't', kind=INVALID)
    assert 'undriven' in refused(tmp_path, '''
module t (input logic a, output logic y);
  logic x;
  assign y = x;
endmodule''', 't')


def test_a_property_in_a_loop_or_a_runtime_initial_property_is_refused(tmp_path):
    assert 'inside a conditional or a loop' in refused(tmp_path, '''
module t (input logic a, output logic y);
  always_comb begin
    y = a;
    if (a) p: assert (y);
  end
endmodule''', 't')
    assert 'not parameter-only' in refused(tmp_path, '''
module t (input logic a, output logic y);
  assign y = a;
  initial begin p: assume (a); end
endmodule''', 't')
