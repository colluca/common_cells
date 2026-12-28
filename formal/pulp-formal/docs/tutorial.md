# Tutorial

In this tutorial we demonstrate how to formally verify an IP with pulp-formal.
We use the leading-zero counter [`cc_lzc`](../../../src/cc_lzc.sv) from the [common_cells](https://github.com/pulp-platform/common_cells) library as a running example.

The tutorial is divided into two parts:

- In [Part 1](#part-1-symbiyosys) we verify the IP with SymbiYosys, for a list of parameter values.
- In [Part 2](#part-2-sv2lean) we verify it with sv2lean, for every parameter value at once.

Along the way, we look at the IP, at its spec, and at everything that pulp-formal generates from them.

## Setup

Everything runs in pulp-formal's [Docker image](usage.md#backends).
Clone common_cells, build the image, and open a shell in it:

```sh
git clone https://github.com/pulp-platform/common_cells.git
cd common_cells
docker build -t pulp-formal --build-context sv2lean=formal/sv2lean formal/pulp-formal
docker run --rm -it --user "$(id -u):$(id -g)" -v "$PWD:/work" pulp-formal
```

The base image is large, so the first build takes a while.
`--build-context` takes sv2lean from this checkout, so that it matches the proofs that we check in Part 2.

The container sees the repository under `/work`, so you can keep editing files on your machine, with your own editor.
Run all following commands in the shell of the container, from the `formal` directory:

```sh
cd formal
make build/formal.flist
mkdir -p build/tutorial
```

The second command has [Bender](https://github.com/pulp-platform/bender) fetch the dependencies of common_cells and list all its source files, including the specs, in `build/formal.flist`.
The list holds absolute paths, so one that you generated outside the container does not work inside it.
The last command creates a directory for the files that we write in this tutorial.

## The IP

`cc_lzc` counts the zeros before the first one of its input:

```systemverilog
module cc_lzc import cc_pkg::*; #(
  parameter int unsigned Width = 2,
  parameter lzc_mode_e   Mode  = LZC_LEADING_ZERO_CNT,
  localparam int unsigned CntWidth = cc_pkg::idx_width(Width)
) (
  input  logic [Width-1:0]    in_i,
  output logic [CntWidth-1:0] cnt_o,
  output logic                empty_o
);
```

`Mode` selects the end to count from: the most significant bit for leading zeros, the least significant bit for trailing zeros.
If the input has no one, `empty_o` is set, and `cnt_o` is `Width - 1` (or 1, if `Width` is 1).
For example, with a `Width` of 5 and `LZC_TRAILING_ZERO_CNT`:

| `in_i` | `cnt_o` | `empty_o` |
|---|---|---|
| `01000` | 3 | 0 |
| `00001` | 0 | 0 |
| `00000` | 4 | 1 |

Going through the bits one by one would give a long combinational path.
Instead, the [RTL](../../../src/cc_lzc.sv) builds a binary tree of multiplexers, whose depth is only `$clog2(Width)`.
Each node says whether there is a one among the input bits below it (`sel_nodes`), and where the first one is (`index_nodes`).
It takes the index of its lower child if that has a one, and the index of its upper child otherwise:

```systemverilog
assign index_nodes[2 ** level - 1 + l] = (sel_nodes[2 ** (level + 1) - 1 + l * 2] == 1'b1)
  ? index_nodes[2 ** (level + 1) - 1 + l * 2] :
    index_nodes[2 ** (level + 1) - 1 + l * 2 + 1];
```

If `Width` is not a power of two, some leaves of the tree have fewer than two input bits.
Three generate blocks tell the leaves apart: `g_reduce` has two bits, `g_base` has one, and `g_out_of_range` has none.
This is the tree for a `Width` of 5, with the indices that it computes for an input without a one:

![The tree of cc_lzc for a Width of 5 and an input without a one. The index of the root comes from the rightmost leaf, node 6, which has no input bits and gives Width - 1.](assets/lzc-tree.svg)

No node has a one below it, so each takes the index of its upper child.
`cnt_o` is therefore the index of the rightmost leaf, which here is not even connected to the input.
Keep this leaf in mind, as this is where the bug was.

## The spec

What the tree computes is hard to see from its index arithmetic.
The [spec](../../specs/cc_lzc/cc_lzc_spec.sv) of `cc_lzc` says it directly.
It has the same ports, and does go through the bits one by one:

```systemverilog
// Input reordered so that bit 0 is the first bit to be counted.
logic [Width-1:0] scan;

always_comb begin
  for (int unsigned i = 0; i < Width; i++) begin
    scan[i] = (Mode == LZC_LEADING_ZERO_CNT) ? in_i[Width-1-i] : in_i[i];
  end
end

always_comb begin
  logic found;
  found   = 1'b0;
  cnt_o   = (Width == 1) ? CntWidth'(1) : CntWidth'(Width - 1);
  empty_o = 1'b1;
  for (int unsigned i = 0; i < Width; i++) begin
    if (!found && scan[i]) begin
      found   = 1'b1;
      cnt_o   = CntWidth'(i);
      empty_o = 1'b0;
    end
  end
end
```

This [executable model](specs.md#executable-model) would make a slow circuit, but it is easy to review.

It defines every output for every input, so it needs neither a restricted [input domain](specs.md#input-domain) nor [care masks](specs.md#completeness-and-care-masks).
Its only assumption is on the parameters, and says for which values the spec is meant:

```systemverilog
initial begin
  legal_width: assume (Width > 0 && Width <= 32'h7FFF_FFFF);
end
```

The upper bound is where SystemVerilog tools stop reading `[Width-1:0]` as a range of `Width` bits.
It becomes important in Part 2.

## Part 1: SymbiYosys

The `yosys` [backend](usage.md#backends) proves each harness with [SymbiYosys](https://github.com/YosysHQ/sby).
It turns the harness into a logic formula, and a solver either proves that no input violates the assertions, or finds one that does.

### Choosing the configurations

To build the formula, the design must be elaborated, with a value for every parameter.
So the [scope](scopes.md#configurations) has to list the configurations to prove.
Let's start with a few widths that are common in practice, in both modes.
Save this as `build/tutorial/scope.yaml`:

```yaml
parameters:
  Width: [1, 2, 4, 8]
  Mode: [LZC_TRAILING_ZERO_CNT, LZC_LEADING_ZERO_CNT]
```

### Running the proof

```sh
pulp-formal prove cc_lzc --scope build/tutorial/scope.yaml --flist build/formal.flist
```

After about ten seconds, pulp-formal reports:

```
cc_lzc: VERIFIED_FOR_DECLARED_CONFIGURATIONS
  obligations:   49 PROVEN
  spec: cc_lzc_spec (executable)
  configurations proven: 8 of 8 declared
  parameters: Width 1, 2, 4, 8; Mode LZC_TRAILING_ZERO_CNT, LZC_LEADING_ZERO_CNT
  report: /work/formal/build/cc_lzc/report.json
```

All obligations are proven, so the [claim](obligations.md#report) is the strongest that a list of configurations allows.
There are 6 obligations for each of the 8 configurations: `interface`, `fragment`, `spec.domain_determinism`, `spec.determinism`, `spec.domain` and `conformance`.
The validity of the scope itself counts as one more, which makes 49.

### What pulp-formal generated

Everything between the scope and this report is in `build/cc_lzc/`:

```
build/cc_lzc/
├── harnesses/
│   ├── conformance/                    one directory for each harness
│   │   ├── top.sv                      its top module
│   │   └── roles.json                  its role table
│   ├── spec.determinism/ ...
│   ├── spec.domain/ ...
│   └── spec.domain_determinism/ ...
├── Mode-LZC_LEADING_ZERO_CNT_Width-1/  one directory for each configuration
│   ├── frontend/                       the ports and the state of the RTL and the spec
│   ├── conformance/
│   │   ├── script.sby                  the input of SymbiYosys
│   │   └── sby/                        its output: logs and traces
│   └── ...
├── ...
└── report.json                         the status of every obligation, and its evidence
```

Let's look at the harness of [`conformance`](obligations.md#conformance).
Its top module gives the same free input to the RTL and to the spec, and has one assertion for each output:

```systemverilog
module pf_conformance import /* ... */ cc_pkg::*; #(
  parameter int unsigned Width = 2,
  parameter lzc_mode_e Mode = LZC_LEADING_ZERO_CNT,
  localparam int unsigned CntWidth = cc_pkg::idx_width(Width)
) (
  input logic [Width-1:0] in_in_i
);
  logic [CntWidth-1:0] dut_cnt_o;
  logic dut_empty_o;
  logic [CntWidth-1:0] spec_cnt_o;
  logic spec_empty_o;
  cc_lzc #(.Width(Width), .Mode(Mode)) i_dut (.in_i(in_in_i), .cnt_o(dut_cnt_o), .empty_o(dut_empty_o));
  cc_lzc_spec #(.Width(Width), .Mode(Mode)) i_spec (.in_i(in_in_i), .cnt_o(spec_cnt_o), .empty_o(spec_empty_o));
  always_comb pf_equal_cnt_o: assert (dut_cnt_o == spec_cnt_o);
  always_comb pf_equal_empty_o: assert (dut_empty_o == spec_empty_o);
endmodule
```

Its role table drops the assertions and assumptions of the RTL.
Those of the spec are not listed, as they keep their default role:

```json
[
  {"action": "remove", "flavor": "assert", "instance": "i_dut"},
  {"action": "remove", "flavor": "assume", "instance": "i_dut"}
]
```

All configurations share this harness, as it has the same parameters as the IP.
The script of each configuration sets them.
This is `script.sby` for a `Width` of 8 and `LZC_LEADING_ZERO_CNT`, with shortened paths:

```
[options]
mode prove
depth 1

[engines]
smtbmc

[script]
plugin -i slang.so
read_slang ... -F build/formal.flist -G Mode=LZC_LEADING_ZERO_CNT -G Width=8 ... harnesses/conformance/top.sv --top pf_conformance
proc
chformal -assert -remove *$pf_conformance.i_dut *$pf_conformance.i_dut.* %u
chformal -assume -remove *$pf_conformance.i_dut *$pf_conformance.i_dut.* %u
flatten
setundef -undriven -anyseq
...
```

`-G` sets the parameters, the `chformal` commands apply the role table, and `setundef` makes every undriven bit a free value.

### Putting the bug back

Until [commit `7b9eae4`](https://github.com/pulp-platform/common_cells/commit/7b9eae4), the leaves without input bits gave the index 0 instead of `Width - 1`.
Put this back in `src/cc_lzc.sv`, by hand or with:

```sh
sed -i "s/= (NumLevels)'(Width - 1);/= '0;/" ../src/cc_lzc.sv
git diff ../src/cc_lzc.sv
```

```diff
           if (unsigned'(k) * 2 > Width - 1) begin : g_out_of_range
             assign sel_nodes[2 ** level - 1 + k] = 1'b0;
-            assign index_nodes[2 ** level - 1 + k] = (NumLevels)'(Width - 1);
+            assign index_nodes[2 ** level - 1 + k] = '0;
           end
```

Run the same proof again:

```sh
pulp-formal prove cc_lzc --scope build/tutorial/scope.yaml --flist build/formal.flist
```

```
cc_lzc: VERIFIED_FOR_DECLARED_CONFIGURATIONS
  obligations:   49 PROVEN
  ...
  parameters: Width 1, 2, 4, 8; Mode LZC_TRAILING_ZERO_CNT, LZC_LEADING_ZERO_CNT
```

The RTL is wrong, and it still passes.
There is nothing wrong with the proof: the claim is true for the configurations it names.
All our widths are powers of two, for which the tree has no leaf without input bits, so `g_out_of_range` is never even elaborated.

Let's prove every width up to 8 instead.
Change the scope to:

```yaml
parameters:
  Width: {range: [1, 8]}
  Mode: [LZC_TRAILING_ZERO_CNT, LZC_LEADING_ZERO_CNT]
```

and run `prove` once more:

```
cc_lzc: PARTIALLY_VERIFIED
  obligations:   4 FAILED, 93 PROVEN
  spec: cc_lzc_spec (executable)
  configurations proven: 12 of 16 declared
  parameters: Width 1..8; Mode LZC_TRAILING_ZERO_CNT, LZC_LEADING_ZERO_CNT
  blocker: 4 obligations not proven: {'FAILED': 4}
  FAILED Mode=LZC_TRAILING_ZERO_CNT,Width=5:conformance: counterexample found (failed: pf_equal_cnt_o)
  FAILED Mode=LZC_TRAILING_ZERO_CNT,Width=6:conformance: counterexample found (failed: pf_equal_cnt_o)
  FAILED Mode=LZC_LEADING_ZERO_CNT,Width=5:conformance: counterexample found (failed: pf_equal_cnt_o)
  FAILED Mode=LZC_LEADING_ZERO_CNT,Width=6:conformance: counterexample found (failed: pf_equal_cnt_o)
  report: /work/formal/build/cc_lzc/report.json
```

This time the bug is caught, at widths 5 and 6.
It does not show at 3 and 7, whose rightmost leaf still has one input bit.

### Reading the counterexample

For each failed obligation, SymbiYosys writes the input that violates the assertion, as a waveform (`trace.vcd`) and as a testbench (`trace_tb.v`):

```sh
cd build/cc_lzc/Mode-LZC_TRAILING_ZERO_CNT_Width-5/conformance/sby/engine_0
grep "PI_in_in_i =" trace_tb.v
cd -
```

```
    PI_in_in_i = 5'b00000;
```

You can open the waveform on your machine with any waveform viewer, e.g. [GTKWave](https://gtkwave.sourceforge.net).
It holds the signals of the harness, and all those inside the RTL and the spec:

| Signal | Value |
|---|---|
| `in_in_i` | `00000` |
| `dut_cnt_o` | `000` |
| `spec_cnt_o` | `100` |
| `dut_empty_o`, `spec_empty_o` | `1` |

This is the input of the [figure](#the-ip): it has no one, so the count comes from the rightmost leaf, which now gives 0 instead of 4.

Undo the change before you go on:

```sh
git checkout ../src/cc_lzc.sv
```

### How many configurations are enough?

The scope that comes with `cc_lzc` lists all widths from 1 to 64, in both modes:

```sh
pulp-formal prove cc_lzc --scope specs/cc_lzc/scope.yaml --flist build/formal.flist
```

```
cc_lzc: VERIFIED_FOR_DECLARED_CONFIGURATIONS
  obligations:   769 PROVEN
  spec: cc_lzc_spec (executable)
  configurations proven: 128 of 128 declared
  parameters: Width 1..64; Mode LZC_TRAILING_ZERO_CNT, LZC_LEADING_ZERO_CNT
```

This takes about a minute and a half on a laptop, and it would have caught the bug.
But what about a width of 65?
We could add it, and 66, and larger ones: for `cc_lzc`, the solver still needs only seconds at a width of 512.
However, the list always ends somewhere, and nothing is proven beyond it.
How far to go, and whether it can have gaps, remains a judgement that somebody has to make for every IP, and our first scope shows how it can go wrong.

An engineer would not argue this way.
They would look at the tree and reason that it is right for *any* width.
Part 2 turns this reasoning into a proof.

## Part 2: sv2lean

[Lean](https://lean-lang.org) is a programming language in which one can also state and prove theorems.
A theorem can start with "for all widths", and Lean's checker accepts a proof only if every step of it holds.
[sv2lean](../../sv2lean/docs/index.md) translates SystemVerilog to Lean without elaborating it, so its parameters remain variables.

Such proofs are not found by a solver, but written by a person or an AI agent.
The `sv2lean` backend therefore works [in two phases](usage.md#single-phase-and-two-phase-backends): `prepare` generates the statements to prove, and `prove` checks the proofs.

### Generating the statements

```sh
pulp-formal prepare cc_lzc --scope specs/cc_lzc/scope.yaml --flist build/formal.flist
```

The RTL, the spec and the harnesses are the same as in Part 1.
What differs is what pulp-formal makes of them, now in `build/cc_lzc/free/`, as the parameters are free:

```
build/cc_lzc/
├── harnesses/ ...                      as in Part 1
└── free/
    ├── lean/
    │   ├── Gen/
    │   │   ├── cc_lzc.lean             the RTL
    │   │   ├── cc_lzc_spec.lean        the spec
    │   │   ├── cc_pkg.lean             what they use of cc_pkg
    │   │   ├── pf_conformance.lean     the harnesses
    │   │   └── ...
    │   └── Propositions.lean           the statements to prove
    └── Proofs.scaffold.lean            a template for the proofs
```

### The RTL in Lean

Open `Gen/cc_lzc.lean`.
Each definition has a comment with the SystemVerilog that it comes from, which we leave out here.
The parameters have become a structure, and the widths functions of them:

```lean
structure Params where
  Width : BitVec 32
  Mode : BitVec 1

def msb_in_i (p : Params) : BitVec 32 :=
  Op.sub p.Width (Op.const 32 1)

@[irreducible] def W_in_i (p : Params) : Nat :=
  Op.rangeWidth (msb_in_i p) 0#32
```

`#!lean BitVec 32` is the type of 32-bit vectors, so `Width` is any value of an `#!sv int unsigned`, and `in_i` has `#!lean W_in_i p` bits, whatever `p` is.

The module itself is a function `run`, from the parameters and the inputs to the outputs.
Generate blocks are not selected, as this would need a value for `Width`.
They are all there, each with its condition.
This is the leaf that had the bug:

```lean
def g_out_of_range (p : Params) (k : BitVec 32) : BitVec 1 :=
  Op.ult (Op.sub p.Width (Op.const 32 1)) (Op.mul k (Op.const 32 2))
```

```lean
let index_nodes_6 := Op.elemWrite true index_nodes_5
  (Op.add (Op.sub (Op.pow2 32 true level_1) (Op.const 32 1)) k_1)
  (Op.resize (W_index_lut_elem p) (Op.resize ((NumLevels p).toNat) (Op.sub p.Width (Op.const 32 1))))
let index_nodes_7 := Op.mux (g_out_of_range p k_1) index_nodes_6 index_nodes_5
```

You can recognize the RTL in it: the element `2 ** level - 1 + k` of `index_nodes` is set to `(NumLevels)'(Width - 1)`, if `g_out_of_range` holds.
The [Translation](../../sv2lean/docs/translation.md) page of sv2lean explains the rules, and its section on [generate blocks](../../sv2lean/docs/translation.md#generate-blocks) covers trees like this one.

`run` is a program, so we can also try it out.
Save this as `build/tutorial/Eval.lean`:

```lean
import Propositions

-- cnt_o of the RTL, and of the spec, for Width = 5 and LZC_TRAILING_ZERO_CNT (0).
#eval (Gen.cc_lzc.run ⟨5, 0⟩ ⟨0b01000⟩ ⟨0, 0, 0, 0, 0⟩).out.cnt_o
#eval (Gen.cc_lzc.run ⟨5, 0⟩ ⟨0b00000⟩ ⟨0, 0, 0, 0, 0⟩).out.cnt_o
#eval (Gen.cc_lzc_spec.run ⟨5, 0⟩ ⟨0b00000⟩ ⟨0⟩).out.cnt_o
```

and run it among the generated files:

```sh
(cd build/cc_lzc/free/lean && lake env lean ../../../tutorial/Eval.lean)
```

```
0x3#3
0x4#3
0x4#3
```

These are 3-bit vectors of value 3, 4 and 4, as in the [table](#the-ip) above.
The first two arguments of `run` are the parameters and the inputs.
The third one holds the [choices](../../sv2lean/docs/translation.md#procedural-code-and-choices): one value for each signal that SystemVerilog may leave undefined, such as a bit that no assignment drives.
These are the free values of the [harnesses](obligations.md#harnesses), which `setundef` introduced in Part 1, so what we prove must hold for all of them.

### The statements to prove

`Propositions.lean` lists the statements, one for each obligation that Part 1 gave to SymbiYosys, and `legal_nonempty`, which says that at least one parameter value is legal.
That of `conformance` is at the end of `Gen/pf_conformance.lean`:

```lean
def prove_objective : Prop :=
  ∀ p : Params,
    prop.i_spec.legal_width p = 1#1 →
    wf p ∧
    ∀ (i : Inputs p) (c : Choices p),
      (prop.pf_equal_cnt_o p i c = 1#1) ∧
      (prop.pf_equal_empty_o p i c = 1#1)
```

It reads: for all parameters `p` that satisfy the assumption `legal_width` of the spec, for all inputs `i` and all choices `c`, both assertions of the harness hold.
The `#!lean ∀ p : Params` is what we could not have in Part 1.
There is no list of widths, and the `parameters` of the scope are not used.

The statement also requires `wf p`, the conditions under which SystemVerilog defines the behaviour of the design, and thus the Lean program means the same.
Elaboration would check some of these for a given width, but here they must hold for all.
For example, every index must be in range, no bit of the tree may have two drivers, and there may be no combinational loop.

### The proof

The proofs of `cc_lzc` are in [`specs/cc_lzc/lean_proofs/Proofs.lean`](../../specs/cc_lzc/lean_proofs/Proofs.lean).
They follow the reasoning of an engineer who looks at the tree, and start from a definition of what both the RTL and the spec compute, the position of the first one:

```lean
/-- `s` says whether the bits `t` hold a one at a position in `[lo, hi)`. If so, `x` is the first
such position, and otherwise `x` is `last`. -/
def First (t : Nat → Bool) (lo hi last : Nat) (s : Bool) (x : Nat) : Prop :=
  (s = true ∧ lo ≤ x ∧ x < hi ∧ t x = true ∧ ∀ j, lo ≤ j → j < x → t j = false) ∨
  (s = false ∧ x = last ∧ ∀ j, lo ≤ j → j < hi → t j = false)
```

The argument has three parts:

1. **The tree is right.**
   If the two children of a node hold the first one of their halves of a block of bits, the node holds that of the whole block:

    ```lean
    theorem First.merge {...} (h : First t lo mid last s x) (h' : First t mid hi last' s' x')
        (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
        First t lo hi last' (s || s') (if s then x else x')
    ```

    `#!lean if s then x else x'` is the multiplexer of the RTL.
    By induction from the leaves to the root, `cnt_o` is the position of the first one of the whole input, however many levels the tree has.

2. **The spec is right.**
   After `i` iterations of its loop, the spec has the first one of the first `i` bits.
   This is an induction too, on the iterations, and uses the same theorem.

3. **There is only one first one**, so the RTL and the spec agree.

This is the idea.
Most of the file, about 1250 lines, connects it to the generated program: that the loops visit each node once, that no 32-bit index overflows, that all indices are in range.

To prove an IP of your own, copy `Proofs.scaffold.lean` to `lean_proofs/Proofs.lean`, next to the scope.
It has one theorem for each statement, with `#!lean sorry`, Lean's placeholder for a missing proof, in place of its proof:

```lean
theorem conformance : Propositions.conformance := by
  sorry
```

### Checking the proof

```sh
pulp-formal prove cc_lzc --backend sv2lean --scope specs/cc_lzc/scope.yaml --flist build/formal.flist
```

```
cc_lzc: VERIFIED
  obligations:   7 PROVEN
  spec: cc_lzc_spec (executable)
  parameters: free, of their declared types: Width int unsigned; Mode lzc_mode_e
  legal values: legal_width: (Width > 0) && (Width <= 32'h7FFF_FFFF)
  scope grid: not used
  report: /work/formal/build/cc_lzc/report.json
```

The claim is now `VERIFIED`, with no restriction to a list of configurations.
The report names the parameter values that it covers: all that the spec declares legal, i.e., every width from 1 to 2<sup>31</sup> − 1, in both modes.
Checking the proof takes a few seconds, less than the 8 configurations of Part 1.

pulp-formal does not take the word of the proof file for it.
It translates the current RTL and spec again, compiles the proofs against the result, and has Lean list what each theorem depends on.
A proof that proves something else, that adds an assumption, or that uses `#!lean sorry` is not accepted.
You can see this with the scaffold:

```sh
mkdir -p build/tutorial/lean_proofs
cp build/cc_lzc/free/Proofs.scaffold.lean build/tutorial/lean_proofs/Proofs.lean
pulp-formal prove cc_lzc --backend sv2lean --scope specs/cc_lzc/scope.yaml --flist build/formal.flist \
    --lean-proofs build/tutorial/lean_proofs
```

```
cc_lzc: UNVERIFIED
  obligations:   4 MISSING, 3 PROVEN
  ...
```

The 3 obligations that are proven need no Lean: the scope, the ports, and that the design is combinational.

### The bug again

Put the bug back, and check the proof:

```sh
sed -i "s/= (NumLevels)'(Width - 1);/= '0;/" ../src/cc_lzc.sv
pulp-formal prove cc_lzc --backend sv2lean --scope specs/cc_lzc/scope.yaml --flist build/formal.flist
```

```
cc_lzc: UNVERIFIED
  obligations:   3 ERROR, 1 MISSING, 3 PROVEN
  ...
  ERROR free:spec.determinism: the proof module does not compile: error: Proofs.lean:355:0: ...
  ...
```

No choice of widths can hide the bug this time.
On the other hand, there is no counterexample: Lean only tells us that the proof does not fit the RTL anymore.
A correct change of the RTL can have the same effect, and then it is the proof that needs an update.
To find out which of the two is the case, run SymbiYosys on some widths, as in Part 1.

Here we already know the counterexample, and with it Lean can even prove that the statement is false.
Save this as `build/tutorial/Refute.lean`:

```lean
import Propositions

theorem no_proof : ¬ Propositions.conformance := by
  intro h
  -- Width = 5, LZC_TRAILING_ZERO_CNT, an input of 0, and 0 for all choices
  have := ((h ⟨5, 0⟩ (by decide +kernel)).2 ⟨0⟩ ⟨0, 0, 0, 0, 0, 0⟩).1
  revert this
  decide +kernel
```

```sh
(cd build/cc_lzc/free/lean && lake env lean ../../../tutorial/Refute.lean)
```

Lean prints nothing, so it accepts the theorem: no proof of `conformance` can exist for this RTL, however hard we try.

Restore the RTL:

```sh
git checkout ../src/cc_lzc.sv
```

## Which one to use

Both parts start from the same RTL, spec and harnesses, and differ in how the harnesses are proven:

| | SymbiYosys | sv2lean |
|---|---|---|
| Parameter values proven | Those that the scope lists | All that the spec declares legal |
| Who finds the proof | The solver | A person or an AI agent; Lean checks it |
| If the RTL is wrong | A counterexample | The proof no longer compiles |
| After a change of the RTL | Run it again | The proof may need an update |
| What it can read | All that Yosys can read, if it is combinational | The [subset](../../sv2lean/docs/subset.md) that sv2lean supports, if it is combinational |
| What you trust | Yosys and the solver | sv2lean's translation and Lean's checker |

They complement each other.
SymbiYosys is the place to start: it needs nothing but a spec and a scope, and its counterexamples are what you want while an IP or its spec still changes.
sv2lean is worth the effort for an IP that is stable and reused with parameters that nobody can foresee, like those of common_cells.
Even then, keep the scope: it takes a few seconds to rule out a real bug before you look for one in a proof.

## Next steps

- [`cc_binary_to_gray`](../../specs/cc_binary_to_gray) is the other IP that is proven for all parameter values. Its proof is much shorter, and is a good one to read next.
- [Translation](../../sv2lean/docs/translation.md) and [Verification](../../sv2lean/docs/verification.md), in the documentation of sv2lean, show how the Lean programs follow from the SystemVerilog, and the statements from a harness.
- [Architecture](architecture.md) describes how pulp-formal itself is built.
