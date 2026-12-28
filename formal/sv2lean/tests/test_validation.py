# Copyright 2026 ETH Zurich and University of Bologna.
# Solderpad Hardware License, Version 0.51, see LICENSE for details.
# SPDX-License-Identifier: SHL-0.51
"""Independent validation of the translation of `cc_binary_to_gray` and `cc_lzc` (plan §12,
level 2).

The Lean kernel proves facts about the generated programs, not that they mean what the SV
means. These tests compare the generated programs, evaluated at concrete widths, with
independent tools on the same sources:

- slang's elaborated widths (its typed AST), at widths in the legal domain and outside it;
- the reflected Gray code, on every input at widths 1, 2, 3 and 13 (Lean `#guard`);
- Verilator's simulation of the RTL and the spec (skipped where Verilator is not installed). For
  `cc_binary_to_gray`, on every input at widths 1, 2, 3 and 13 and on seeded random inputs at
  width 64. For `cc_lzc`, whose RTL is a tree of generate blocks, in both modes, on every input
  at widths 1 to 8 and on seeded inputs at widths 13 and 16, and for two values of the choices.

This is testing at sampled widths: it is evidence about the translator, never a proof."""

import json
import os
import random
import shutil
import subprocess

import pytest

from conftest import HERE, REPO, lake, lean_build, needs_lake, translate

GRAY = [REPO / 'src' / 'cc_binary_to_gray.sv',
        REPO / 'formal' / 'specs' / 'cc_binary_to_gray' / 'cc_binary_to_gray_spec.sv']
# Widths slang elaborates: inside the legal domain (1 .. 2^31-1) up to its own size limit
# (2^24-1 bits, and the RTL's a_ext has Width+1), and the two edges of the declared type
# outside it, where the ranges are not Width bits.
SLANG_WIDTHS = [(1, "1"), (2, "2"), (3, "3"), (13, "13"), (64, "64"),
                (2 ** 24 - 2, str(2 ** 24 - 2)), (0, "0"), (2 ** 32 - 1, "32'hFFFFFFFF")]


LZC = [REPO / 'src' / 'cc_pkg.sv', REPO / 'src' / 'cc_lzc.sv',
       REPO / 'formal' / 'specs' / 'cc_lzc' / 'cc_lzc_spec.sv']


def lean_eval(tmp_path, exprs, ip='cc_binary_to_gray', files=GRAY):
    """The values of the Lean expressions `exprs` (over the generated modules of `ip` and its
    spec), by `#eval`."""
    translate(tmp_path, {}, [ip, ip + '_spec'], files=files, out=tmp_path / 'gen')
    src = tmp_path / 'Values.lean'
    src.write_text('\n'.join(['import Gen.{}'.format(ip), 'import Gen.{}_spec'.format(ip), ''] +
                             ['#eval toString ({})'.format(e) for e in exprs]) + '\n')
    rc, log = lean_build(tmp_path / 'lean', [tmp_path / 'gen'], [])
    assert rc == 0, log[-2000:]
    shutil.copy(str(src), str(tmp_path / 'lean' / 'Values.lean'))
    env = dict(os.environ)
    env['PATH'] = os.path.dirname(lake()) + os.pathsep + env.get('PATH', '')
    p = subprocess.run([lake(), 'env', 'lean', '--json', 'Values.lean'], cwd=str(
        tmp_path / 'lean'), stdout=subprocess.PIPE, universal_newlines=True, env=env,
        timeout=600)
    msgs = [json.loads(line) for line in p.stdout.splitlines() if line.startswith('{')]
    errors = [m['data'] for m in msgs if m['severity'] == 'error']
    assert not errors, errors
    values = [m['data'].strip().strip('"') for m in msgs if m['severity'] == 'information']
    assert len(values) == len(exprs), values
    return values


def slang_widths(width_text):
    """slang's elaborated widths of the RTL (a_i, a_ext) and the spec (a_i) at a value."""
    import pyslang
    from pyslang import ast, syntax
    out = []
    text = '\n'.join(f.read_text() for f in GRAY)
    for top, signal in (('cc_binary_to_gray', 'a_ext'), ('cc_binary_to_gray_spec', None)):
        opts = ast.CompilationOptions()
        top_name, override = top, 'Width={}'.format(width_text)   # slang keeps views of these
        opts.topModules = {top_name}
        opts.paramOverrides = [override]
        comp = ast.Compilation(pyslang.Bag([opts]))
        tree = syntax.SyntaxTree.fromText(text)
        comp.addSyntaxTree(tree)
        [inst] = comp.getRoot().topInstances
        widths = {p.name: p.type.bitWidth for p in inst.body.portList}
        out.append(widths['a_i'])
        if signal:
            [var] = [m for m in inst.body if m.name == signal]
            out.append(var.type.bitWidth)
    return out


@needs_lake
def test_generated_widths_agree_with_slang_inside_and_outside_the_legal_domain(tmp_path):
    pytest.importorskip('pyslang')
    exprs = []
    for value, _ in SLANG_WIDTHS:
        p = '(⟨BitVec.ofNat 32 {}⟩ : Gen.cc_binary_to_gray.Params)'.format(value)
        q = '(⟨BitVec.ofNat 32 {}⟩ : Gen.cc_binary_to_gray_spec.Params)'.format(value)
        exprs.append('[Gen.cc_binary_to_gray.W_a_i {0}, Gen.cc_binary_to_gray.W_a_ext {0}, '
                     'Gen.cc_binary_to_gray_spec.W_a_i {1}]'.format(p, q))
    lean = lean_eval(tmp_path, exprs)
    for (value, text), got in zip(SLANG_WIDTHS, lean):
        assert json.loads(got) == slang_widths(text), (value, got)


@needs_lake
def test_generated_programs_evaluate_to_the_gray_code(tmp_path):
    translate(tmp_path, {}, ['cc_binary_to_gray', 'cc_binary_to_gray_spec'], files=GRAY,
              out=tmp_path / 'gray')
    rc, log = lean_build(tmp_path / 'lean', [tmp_path / 'gray'], [HERE / 'lean' / 'EvalGray.lean'])
    assert rc == 0, log[-3000:]


GENERATE = HERE / 'sv' / 'generate.sv'


@needs_lake
def test_generated_logic_and_its_obligations(tmp_path):
    """`Generate.lean` proves that the obligations of the correct module of `generate.sv` hold,
    and that those of the broken ones do not."""
    translate(tmp_path, {}, ['chain', 'two_drivers', 'comb_loop', 'beyond'], files=[GENERATE],
              out=tmp_path / 'gen')
    rc, log = lean_build(tmp_path / 'lean', [tmp_path / 'gen'], [HERE / 'lean' / 'Generate.lean'])
    assert rc == 0, log[-3000:]


@needs_lake
def test_a_past_bug_of_the_lzc_shows_in_its_translation(tmp_path):
    """Before commit 7b9eae4, `cc_lzc` returned the wrong count for an input without a one, at
    widths such as 5, whose tree has a leaf beyond the input."""
    [pkg, rtl, spec] = LZC
    fixed = "index_nodes[2 ** level - 1 + k] = (NumLevels)'(Width - 1);"
    assert rtl.read_text().count(fixed) == 1
    old = tmp_path / 'cc_lzc.sv'
    old.write_text(rtl.read_text().replace(fixed, "index_nodes[2 ** level - 1 + k] = '0;"))
    count = ('(Gen.{m}.run ⟨{w}#32, 0#1⟩ ⟨0⟩ {c}).out.cnt_o.toNat')
    exprs = [count.format(m=m, w=w, c=c) for w in (4, 5) for m, c in (
        ('cc_lzc', '⟨0, 0, 0, 0, 0⟩'), ('cc_lzc_spec', '⟨0⟩'))]
    assert lean_eval(tmp_path, exprs, 'cc_lzc', [pkg, old, spec]) == ['3', '3', '0', '4']


def verilator():
    return shutil.which('verilator')


def differential_cases():
    """(width, inputs as a Lean list expression, inputs) of the differential tests: every input
    at small widths, seeded random ones at width 64."""
    rng = random.Random(20261221)
    cases = [(w, 'List.range (2 ^ {})'.format(w), list(range(2 ** w))) for w in (1, 2, 3, 13)]
    ins = [rng.randrange(2 ** 64) for _ in range(200)]
    cases.append((64, str(ins), ins))
    return cases


def lean_outputs(tmp_path, cases):
    """[[RTL output, spec output] per input] of the generated programs, per case."""
    exprs = []
    for w, ins, _ in cases:
        p = '(⟨BitVec.ofNat 32 {}⟩ : Gen.cc_binary_to_gray.Params)'.format(w)
        q = '(⟨BitVec.ofNat 32 {}⟩ : Gen.cc_binary_to_gray_spec.Params)'.format(w)
        exprs.append(('({ins}).map fun n => [(Gen.cc_binary_to_gray.run {p} '
                      '⟨BitVec.ofNat _ n⟩ ⟨⟩).out.z_o.toNat, (Gen.cc_binary_to_gray_spec.run {q} '
                      '⟨BitVec.ofNat _ n⟩ ⟨0⟩).out.z_o.toNat]').format(ins=ins, p=p, q=q))
    return [json.loads(x) for x in lean_eval(tmp_path, exprs)]


@needs_lake
def test_lean_side_of_the_differential_harness(tmp_path):
    """The Lean half of the Verilator comparison, checked against the Gray code."""
    cases = differential_cases()
    for (w, _, inputs), outs in zip(cases, lean_outputs(tmp_path, cases)):
        assert len(outs) == len(inputs)
        assert all(d == s == n ^ (n >> 1) for n, (d, s) in zip(inputs, outs)), w


@needs_lake
@pytest.mark.skipif(verilator() is None, reason='needs Verilator (differential simulation)')
def test_generated_programs_agree_with_verilator(tmp_path):
    cases = differential_cases()
    for (w, _, inputs), expected in zip(cases, lean_outputs(tmp_path, cases)):
        wd = tmp_path / 'verilator_{}'.format(w)
        wd.mkdir()
        (wd / 'inputs.txt').write_text(''.join('{:x}\n'.format(n) for n in inputs))
        (wd / 'tb.sv').write_text('''
module tb;
  localparam int unsigned W = {w};
  logic [W-1:0] a, z_dut, z_spec;
  logic [63:0] mem [{n}];
  cc_binary_to_gray      #(.Width(W)) i_dut  (.a_i(a), .z_o(z_dut));
  cc_binary_to_gray_spec #(.Width(W)) i_spec (.a_i(a), .z_o(z_spec));
  initial begin
    $readmemh("inputs.txt", mem);
    for (int k = 0; k < {n}; k++) begin
      a = mem[k][W-1:0];
      #1;
      $display("%0d %0d", z_dut, z_spec);
    end
    $finish;
  end
endmodule
'''.format(w=w, n=len(inputs)))
        got = simulate(wd, GRAY)
        assert len(got) == len(inputs), got
        assert got == expected, 'width {}: first mismatch at input {}'.format(w, next(
            (inputs[k] for k, (a, b) in enumerate(zip(got, expected)) if a != b), None))


def simulate(wd, files):
    """Build the testbench `tb.sv` in the directory `wd` with `files` and run it. Returns the
    integers on each line it prints."""
    build = subprocess.run([verilator(), '--binary', '-Wno-fatal', '-DSYNTHESIS',
                            '-I' + str(REPO / 'include'), '--top-module', 'tb'] +
                           [str(f) for f in files] + ['tb.sv', '-o', 'sim'],
                           cwd=str(wd), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           universal_newlines=True, timeout=1800)
    assert build.returncode == 0, build.stdout[-3000:]
    run = subprocess.run([str(wd / 'obj_dir' / 'sim')], cwd=str(wd), stdout=subprocess.PIPE,
                         universal_newlines=True, timeout=600)
    return [[int(x) for x in line.split()] for line in run.stdout.splitlines()
            if line.strip() and line.split()[0].isdigit()]


@needs_lake
@pytest.mark.skipif(verilator() is None, reason='needs Verilator (differential simulation)')
def test_generated_lzc_agrees_with_verilator(tmp_path):
    """One testbench holds an instance of `cc_lzc` and of its spec for each width and mode."""
    rng = random.Random(20261228)
    cases = [(w, m, list(range(2 ** w)) if w <= 8 else
              [0, 1, 2 ** (w - 1), 2 ** w - 1] + [rng.randrange(2 ** w) >> rng.randrange(w)
                                                  for _ in range(30)])
             for w in (1, 2, 3, 4, 5, 6, 7, 8, 13, 16) for m in (0, 1)]
    blocks, exprs = [], []
    for k, (w, m, inputs) in enumerate(cases):
        blocks.append('''
  logic [{w}-1:0] a{k};
  logic [cc_pkg::idx_width({w})-1:0] c{k}, d{k};
  logic e{k}, f{k};
  cc_lzc      #(.Width({w}), .Mode(cc_pkg::lzc_mode_e'({m}))) i_dut{k}  (a{k}, c{k}, e{k});
  cc_lzc_spec #(.Width({w}), .Mode(cc_pkg::lzc_mode_e'({m}))) i_spec{k} (a{k}, d{k}, f{k});
  task run{k}(input logic [{w}-1:0] v);
    a{k} = v; #1; $display("%0d %0d %0d %0d", c{k}, e{k}, d{k}, f{k});
  endtask'''.format(w=w, m=m, k=k))
        for ones in (0, 1):
            fill = '(BitVec.ofInt _ (-{}))'.format(ones)
            exprs.append(('({ins} : List Nat).map fun n => let r := Gen.cc_lzc.run ⟨{w}#32, {m}#1⟩ '
                          '⟨BitVec.ofNat _ n⟩ ⟨{c}, {c}, {c}, {c}, {c}⟩; '
                          'let s := Gen.cc_lzc_spec.run ⟨{w}#32, {m}#1⟩ ⟨BitVec.ofNat _ n⟩ ⟨{c}⟩; '
                          '[r.out.cnt_o.toNat, r.out.empty_o.toNat, s.out.cnt_o.toNat, '
                          's.out.empty_o.toNat]').format(ins=inputs, w=w, m=m, c=fill))
    calls = ['    run{}({});'.format(k, "{}'d{}".format(w, n))
             for k, (w, _, inputs) in enumerate(cases) for n in inputs]
    (tmp_path / 'tb.sv').write_text('module tb;{}\n  initial begin\n{}\n    $finish;\n  end\n'
                                    'endmodule\n'.format(''.join(blocks), '\n'.join(calls)))
    got = simulate(tmp_path, LZC)
    lean = [json.loads(x) for x in lean_eval(tmp_path, exprs, 'cc_lzc', LZC)]
    assert len(got) == len(calls)
    for k, (w, m, inputs) in enumerate(cases):
        expected, got = got[:len(inputs)], got[len(inputs):]
        assert lean[2 * k] == expected, (w, m)
        assert lean[2 * k + 1] == expected, (w, m)
