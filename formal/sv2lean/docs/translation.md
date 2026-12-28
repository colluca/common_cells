# Translation

This page illustrates how sv2lean translates SystemVerilog to Lean.
It works through an [example](#example), and then describes the rules that the example does not show in full:
[sizing and signedness](#sizing-and-signedness), the [obligations](#obligations) that the translation introduces, [generate blocks](#generate-blocks) and [packages](#packages). How the tool itself is organized is described in
[Architecture](architecture.md).

## Example

Each module becomes a Lean program: a pure function `run` that maps the values of the module's
inputs to the values of its outputs, as its combinational logic computes them. A module with
parameters becomes a family of such functions, one per parameter value. Proofs about the module
are statements about `run`, so the translation must make `run` compute what the SV computes.

This section builds one example up in steps, each adding one concept. Until the last step,
[SVCore IR](#svcore-ir), the Lean is a simplified version of what the tool emits, so that each step
introduces a single concept.

### A module

`mask` passes the bits of `a_i` that `m_i` selects:

```sv
module mask (
  input  logic [3:0] a_i,
  input  logic [3:0] m_i,
  output logic [3:0] z_o
);
  assign z_o = a_i & m_i;
endmodule
```

Its inputs and outputs each become a structure, with one field per port, and `run` maps one to
the other:

```lean
namespace Gen.mask

structure Inputs where
  a_i : BitVec 4
  m_i : BitVec 4

structure Outputs where
  z_o : BitVec 4

def run (i : Inputs) : Outputs :=
  { z_o := i.a_i &&& i.m_i }

end Gen.mask
```

Each module's definitions live in the namespace `#!lean Gen.<module>`, so that modules do not clash:
outside it, they are `#!lean Gen.mask.Inputs`, `#!lean Gen.mask.Outputs` and `#!lean Gen.mask.run`. In the following
examples we leave the namespace out for brevity.

### Parameters

Making the width a parameter `W`:

```sv
module mask #(
  parameter int unsigned W = 4
) (
  input  logic [W-1:0] a_i,
  input  logic [W-1:0] m_i,
  output logic [W-1:0] z_o
);
  assign z_o = a_i & m_i;
endmodule
```

The parameters become a structure too, and the bounds and widths definitions over it:

```lean
structure Params where
  W : BitVec 32

def msb_a_i (p : Params) : BitVec 32 :=             -- the bound W-1
  p.W - 1

@[irreducible] def W_a_i (p : Params) : Nat :=      -- the width of [W-1:0]
  rangeWidth (msb_a_i p) 0#32

structure Inputs (p : Params) where
  a_i : BitVec (W_a_i p)
  m_i : BitVec (W_a_i p)

structure Outputs (p : Params) where
  z_o : BitVec (W_a_i p)

def run (p : Params) (i : Inputs p) : Outputs p :=
  { z_o := i.a_i &&& i.m_i }
```

A parameter keeps its declared SV type, here a 32-bit `#!lean BitVec`. The width of a range
`#!sv [msb:lsb]` is `#!lean rangeWidth msb lsb`, i.e., `|msb − lsb| + 1`
with the bounds read as signed 32-bit values (see [Obligations](#obligations)), so the bound `0`
is the 32-bit literal `#!lean 0#32`. The ports declared `#!sv [W-1:0]` share one width. Widths are
`#!lean @[irreducible]`: Lean does not unfold them by itself, so types keep their names
(`#!lean BitVec (W_a_i p)`).

### Well-formedness

Adding an output `hi_o` with the top bit of `z_o`:

```sv
  output logic         hi_o
  ...
  assign hi_o = z_o[W-1];
```

The bit-select `#!sv z_o[W-1]` is legal only if bit `W-1` lies in `#!sv [W-1:0]`, so it emits
the obligation `W ≥ 1` (see [Obligations](#obligations)). The well-formedness condition `wf` is
the conjunction of a module's obligations, here only this one. `Outputs` gets the field `hi_o`:

```lean
def wf (p : Params) : Prop :=                        -- z_o[W-1] lies in [W-1:0]
  1 ≤ p.W

structure Outputs (p : Params) where
  z_o  : BitVec (W_a_i p)
  hi_o : BitVec 1

def run (p : Params) (i : Inputs p) : Outputs p :=
  let z_o  := i.a_i &&& i.m_i
  let hi_o := z_o.extractLsb' (W_a_i p - 1) 1
  { z_o, hi_o }
```

The bit-select becomes [`#!lean BitVec.extractLsb'`](https://leanprover-community.github.io/mathlib4_docs/Init/Data/BitVec/Basic.html#BitVec.extractLsb'),
which takes the start bit and the width of the slice.

`run` itself does not need `wf`. `wf` matters
only to objectives, which must prove it for all legal parameters
(see [Properties and objectives](#properties-and-objectives)).

### Procedural code and choices

Masking only when `en_i` is set, in an `#!sv always_comb`, with `en_i` added to the ports:

```sv
  always_comb begin
    z_o = a_i;
    if (en_i) z_o = a_i & m_i;
  end
```

Blocking assignments become `#!lean let`s with fresh names. An `#!sv if` computes both branches and binds
a `mux`, i.e., an `#!lean if`, for each variable they assign differently:

```lean
def run (p : Params) (i : Inputs p) : Outputs p :=
  let z_o   := i.a_i &&& i.m_i
  let z_o_1 := if i.en_i = 1 then z_o else i.a_i
  let hi_o  := z_o_1.extractLsb' (W_a_i p - 1) 1
  { z_o := z_o_1, hi_o }
```

If a block reads a variable before assigning it, SV gives it the value it held when the block
last ran, i.e., a latch. The same happens when only one branch of an `#!sv if` assigns a
variable, or when a write sets only some of its bits. Dropping the default `#!sv z_o = a_i;`
makes `mask` a latch: when `en_i` is clear, `z_o` keeps its previous value.

The model does not track that previous value. Instead, each such value becomes a *choice*: an
extra input of `run`, separate from the ports and left unconstrained:

```lean
structure Choices (p : Params) where
  z_o_1 : BitVec (W_a_i p)                           -- z_o before the block assigns it

def run (p : Params) (i : Inputs p) (c : Choices p) : Outputs p :=
  let z_o   := i.a_i &&& i.m_i
  let z_o_2 := if i.en_i = 1 then z_o else c.z_o_1
  let hi_o  := z_o_2.extractLsb' (W_a_i p - 1) 1
  { z_o := z_o_2, hi_o }
```

A prove objective must hold for every value of the choices, so it also holds for whatever value
the latch actually holds: this is sound. In a design without latches the outputs do not depend
on the choices, and proving this shows that the block is purely combinational. The rest of this
section keeps the default assignment, so `mask` has no choices.

### Instances

`top` instantiates `mask`:

```sv
module top #(
  parameter int unsigned W = 4
) (
  input  logic         en_i,
  input  logic [W-1:0] a_i,
  input  logic [W-1:0] m_i,
  output logic [W-1:0] z_o
);
  logic hi;
  mask #(.W(W)) i_mask (.en_i(en_i), .a_i(a_i), .m_i(m_i), .z_o(z_o), .hi_o(hi));
endmodule
```

`#!lean i_mask.params` computes the parameters of the instance from `top`'s, as `#(.W(W))` says.
`#!lean Gen.top` runs `#!lean Gen.mask` with them, and its `wf` includes the child's:

```lean
def i_mask.params (p : Params) : Gen.mask.Params :=
  { W := p.W }

def wf (p : Params) : Prop :=
  Gen.mask.wf (i_mask.params p)

def run (p : Params) (i : Inputs p) : Outputs p :=
  let i_mask_out := Gen.mask.run (i_mask.params p) ⟨i.en_i, i.a_i, i.m_i⟩
  { z_o := i_mask_out.z_o }
```

Every instance has its own choices. A parent module adds its children's choices to its own and
names them by instance path: had `mask` kept its latch, `#!lean Gen.top` would have the choice
`i_mask__z_o_1`, and pass it to `#!lean Gen.mask.run`.

### Properties and objectives

`top` becomes a verification harness by adding an assumption on its parameter and an assertion that the output
sets no bit that the input does not:

```sv
  initial legal_w: assume (W > 0);
  always_comb no_new_bits: assert ((z_o | a_i) == a_i);
```

Each property becomes a predicate `#!lean def prop.<label>`, which gives its value as a `#!lean Bool`. A
property that reads signals is evaluated in `run`, which from now on returns a `Result`: the
`Outputs` in `out`, and in `prop` a structure `Props` with a field per such property. Its
predicate takes the parameters and the inputs and reads that field. A property that reads only
the parameters, like `legal_w`, is not in `Props`: its predicate takes only the parameters. What
to check is not written in the SV but given to the tool as an *objective* (see
[Verification](verification.md)). A prove objective states that the assertion holds for every
input, for all the parameters that meet the assumption:

```lean
structure Props (p : Params) where
  no_new_bits : Bool

structure Result (p : Params) where
  out  : Outputs p
  prop : Props p

def run (p : Params) (i : Inputs p) : Result p :=
  let z_o := (Gen.mask.run (i_mask.params p) ⟨i.en_i, i.a_i, i.m_i⟩).out.z_o
  { out := { z_o }, prop := { no_new_bits := (z_o ||| i.a_i) == i.a_i } }

def prop.legal_w (p : Params) : Bool :=
  0 < p.W

def prop.no_new_bits (p : Params) (i : Inputs p) : Bool :=
  (run p i).prop.no_new_bits

def prove_objective : Prop :=
  ∀ p, prop.legal_w p → wf p ∧ ∀ i, prop.no_new_bits p i
```

`#!lean prop.legal_w` becomes a hypothesis of `prove_objective`. Under it, `prove_objective` requires two things: `wf`, which holds because
`W > 0` gives the `W ≥ 1` of `mask`'s bit-select, and `#!lean prop.no_new_bits` for every input, which is
the assertion itself. With choices, the objective
quantifies over them as over the inputs: had `mask` kept its latch, `prove_objective` would not hold,
since with `en_i` clear `z_o` is the choice, which may set bits that `a_i` does not.

The properties of an instance are named by its path. `Props` would have a field `i_mask` holding
`#!lean Gen.mask.Props`: had `mask` an assertion `no_new_bits`, `#!lean prop.i_mask.no_new_bits p i` would be
`#!lean (run p i).prop.i_mask.no_new_bits`. Had it an assumption `legal_w` on its parameters,
`#!lean prop.i_mask.legal_w p` would be `#!lean Gen.mask.prop.legal_w (i_mask.params p)`: `mask`'s own
predicate, applied to the parameters that `top` gives the instance.

In general, the objective collects the assumptions and assertions of the top and of every
instance inside it. Let `SA` and `SG` be the assumptions and assertions that read only the
parameters, and `DA` and `DG` the others (`S` for static, `D` for dynamic; `A` for assumption, `G`
for guarantee). A quantifier extends to the end of the formula, as in Lean:

- prove: `#!lean ∀ p, SA p → (wf p ∧ SG p ∧ (∀ i c, DA p i c → DG p i c))`;
- cover: `#!lean ∀ p, SA p → (wf p ∧ SG p ∧ (∃ i c, DA p i c ∧ C p i c))`, with `C` the cover statements of the
  top;
- witness: `#!lean ∃ p, SA p ∧ wf p ∧ SG p ∧ (∃ i c, DA p i c ∧ C p i c)`, so that some legal parameter
  value exists, which prove and cover objectives do not require.

### SVCore IR

So far, `run` has applied Lean's `#!lean BitVec` operations directly, as in `#!lean i.a_i &&& i.m_i`. The tool
does not: it writes each SV operation as an operation of SVCore
([`SVCore.lean`](../lean/SVCore.lean)), a subset of SV defined in Lean. An SVCore operation is
a Lean function in the namespace `#!lean SVCore.Op`, and its body is what the operation means:

```lean
def Op.and {w : Nat} (x y : BitVec w) : BitVec w :=
  x &&& y

def Op.mux {w : Nat} (c : BitVec 1) (t e : BitVec w) : BitVec w :=
  if c.getLsbD 0 then t else e
```

The `mask` module, without latch, becomes:

```lean
def msb_a_i (p : Params) : BitVec 32 :=
  Op.sub p.W (Op.const 32 1)

@[irreducible] def W_a_i (p : Params) : Nat :=
  Op.rangeWidth (msb_a_i p) 0#32

def wf (p : Params) : Prop :=
  partSelectOk (msb_a_i p) 0#32 (msb_a_i p) (msb_a_i p)

def run (p : Params) (i : Inputs p) : Outputs p :=
  let z_o   := Op.and i.a_i i.m_i
  let z_o_1 := Op.mux i.en_i z_o i.a_i
  let hi_o  := Op.slice (Op.sliceLo 0#32 (msb_a_i p)) 1 z_o_1
  { z_o := z_o_1, hi_o }
```

The bound `W-1` is [`#!lean Op.sub`](../lean/SVCore.lean#L101) and [`#!lean Op.const`](../lean/SVCore.lean#L76),
the `#!sv if` an [`#!lean Op.mux`](../lean/SVCore.lean#L134), and the bit-select an
[`#!lean Op.slice`](../lean/SVCore.lean#L143). Some SVCore operations have no operator in the SV source,
but SV applies them implicitly: the width of a range is [`#!lean Op.rangeWidth`](../lean/SVCore.lean#L211),
and the start bit of a select, an offset from the least significant bit, is
[`#!lean Op.sliceLo`](../lean/SVCore.lean#L215), computed from the bounds of the select and of the
declaration.

The translation thus has two steps, which can be reviewed separately. The translator chooses an
SVCore operation for each SV operation, e.g. [`#!lean Op.and`](../lean/SVCore.lean#L89) for `#!sv a & b`,
but never states what an operation means. [`SVCore.lean`](../lean/SVCore.lean) does, once for every
module, and a reviewer can check each operation against the SV standard there. Obligations are
likewise predicates of SVCore (see [Obligations](#obligations)): for `#!sv z_o[W-1]`, `wf` above
states [`partSelectOk`](../lean/SVCore.lean#L240), where the [Well-formedness](#well-formedness)
step states `#!lean 1 ≤ p.W`. The generated Lean is written directly only where it has no meaning of SV:
`#!lean let`s, tuples, structures, parameter values, and the `run` of a child module.

## Sizing and signedness

Expressions follow SV's sizing rules. An expression is typed bottom-up (self-determined width
and signedness), then evaluated in its context: operands of `#!sv + - & | ^ ~ ?:` are extended to
the context width, zero- or sign-extended according to the signedness of the whole expression;
a comparison sizes its operands to the larger of the two; `#!sv && || !` reduce their operands to
one bit; an assignment evaluates its right-hand side at `max(rhs, lhs)` bits and truncates to
the target. An unbased unsized literal takes its context's width. A power `#!sv 2 ** e` has the
type of its base, `#!sv int`, whatever `e` is, and so has `#!sv $clog2`.

A cast to a size, `#!sv W'(e)`, evaluates `e` at its own width, and then truncates or extends the
result to `W` bits, according to the signedness of `e`.

Widths are symbolic `#!lean Nat` terms over the parameters, combined with `#!lean max` and simplified only
syntactically, so the generated widths stay as SV sizing makes them.

## Obligations

A range `#!sv [msb:lsb]` has `|msb − lsb| + 1` bits, its bounds read as signed 32-bit values.
Selects are translated only on descending ranges (`msb ≥ lsb`). Since bounds are symbolic in
the parameters (`#!sv [N-1:0]` is ascending for `N = 0`), the translator does not assume this but
emits it as an obligation. For `#!sv logic [N-1:0] a`:

- a part-select `#!sv a[W-1:0]` emits [`partSelectOk`](../lean/SVCore.lean#L240), i.e., a check that both ranges are descending and the select lies
  within the declaration: `N-1 ≥ 0`, `W-1 ≥ 0` and `W-1 ≤ N-1`, so `1 ≤ W ≤ N`. A constant
  bit-select `#!sv a[3]` is the part-select `#!sv a[3:3]`: `N ≥ 1` and `3 ≤ N-1`;
- a dynamic bit write `#!sv a[sel] = d` emits [`rangeDesc`](../lean/SVCore.lean#L233), i.e., a check that the declared range is
  descending: `N-1 ≥ 0`, so `N ≥ 1`;
- a dynamic read emits [`rangeDesc`](../lean/SVCore.lean#L233) too, and [`inRange`](../lean/SVCore.lean#L248), i.e., a check that its index selects a
  bit in every iteration of the loops around it. The read `#!sv a[2*k]` in
  `#!sv for (int k = M-1; k >= 0; k--)` emits `N ≥ 1` and, for every `0 ≤ k < M`, `0 ≤ 2k` and
  `2k ≤ N-1`, so `2k < N`.

In a packed array `#!sv logic [N-1:0][W-1:0] a`, the index of `#!sv a[i]` selects one of `N`
elements, so the same obligations are about `N`, and not about the `N * W` bits.

A replication `#!sv {C{x}}` and a cast to a size `#!sv C'(x)` emit `0 < C`. The obligations of a module and its
instances make up its well-formedness condition `wf`, which every objective must prove for the
legal parameters.

SV leaves an out-of-range read as `X`, which a bitvector cannot hold; the model reads `0`
instead. This mismatch is harmless: `wf` requires every dynamic read to be in range, so no proof
ever sees that `0`. An out-of-range write needs no such obligation, since it has no effect in SV
and the model matches it exactly.

## Generate blocks

`chain` computes the parity of `a_i` with a chain of XORs, or passes its only bit through:

```sv
module chain #(
  parameter int unsigned W = 4
) (
  input  logic [W-1:0] a_i,
  output logic         z_o
);
  if (W == 1) begin : gen_wire
    assign z_o = a_i[0];
  end else begin : gen_chain
    logic [W:0] x;
    assign x[0] = 1'b0;
    for (genvar k = 0; k < W; k++) begin : gen_xor
      assign x[k+1] = x[k] ^ a_i[k];
    end
    assign z_o = x[W];
  end
endmodule
```

Elaboration keeps one of the two blocks, and unrolls the loop into `W` assignments. With `W`
free there is nothing to elaborate, so the translation covers all cases at once.

### Conditions

The condition of a generate `#!sv if` becomes a definition over the parameters, named after the
block. Both blocks are translated, and a `mux` on the condition selects the driver of each signal
that they assign:

```lean
def gen_wire (p : Params) : BitVec 1 :=
  Op.eq p.W (Op.const 32 1)

def run (p : Params) (i : Inputs p) (c : Choices p) : Outputs p :=
  ...
  { z_o := Op.mux (gen_wire p) z_o z_o_1 }
```

An obligation of a block holds only if the block exists: that `#!sv x[W]` lies in `#!sv [W:0]` is
stated as `#!lean gen_wire p = 0#1 → ...`. The signals and local parameters declared in a block are
visible in it only, so a use outside it is an error. In Lean they all live in the namespace of the
module, so two blocks that declare the same name are not supported.

### Loops

A generate loop becomes a loop over the signal that it drives, here
[`#!lean Op.forUp`](../lean/SVCore.lean#L188): iteration `k` writes bit `k+1` of `x`. A bit that no driver
assigns has no value, so the loop starts from a [choice](#procedural-code-and-choices). Unlike an
assignment in an `#!sv always_comb`, a driver of a bit that does not exist is an error, so each
driver emits [`inRange`](../lean/SVCore.lean#L248).

In a loop of an `#!sv always_comb`, iterations run in order and each sees what the previous ones
wrote. The drivers of a generate loop have no order: they are equations, which hold together once
the logic has settled. [`#!lean Op.settle`](../lean/SVCore.lean#L202) gives this meaning. It evaluates every driver of the signal at
once, from the values `x` had before, and repeats this as many times as the signal has bits:

```lean
  let x := Op.settle (W_x p) c.x fun x =>
    let s := Op.bitWrite true x 0#32 (Op.const 1 0)                -- x[0] = 0
    Op.forUp (count_k p) s fun k s =>                              -- x[k+1] = x[k] ^ a_i[k]
      Op.bitWrite true s (Op.add k (Op.const 32 1))
        (Op.xor (Op.bitRead true x k) (Op.bitRead true i.a_i k))
```

After the first step `x[0]` has its final value, after the second `x[1]`, and so on. The initial
value is a choice, i.e., arbitrary, and this makes the translation sound without any argument about
the number of steps. In the hardware, `x` has some value that satisfies all the equations. If
`settle` starts from this value, every step leaves it unchanged, so it is one of the values that
`run` can give (theorem `settle_of_solution` in [`Lemmas.lean`](../lean/SVCore/Lemmas.lean)). What is
proven for every choice is thus proven for the hardware too.

A signal that its own drivers do not read needs no `settle`, only the loop.

### One driver, and no loops

Two mistakes that elaboration reports for given parameters become obligations here, since the
bits that a driver writes and reads depend on the parameters:

- **Each bit has one driver.** A function `owner` must exist that gives, for the position of each
  bit, the driver that writes it: a list with the number of the assignment, and the iterations of
  the loops around it. If two drivers write the same bit, no function can give both answers. With
  [`position`](../lean/SVCore.lean#L259) the position that an index selects:

    ```lean
    ∃ owner : Nat → List Nat,
      owner (position true 0#32) = [0] ∧
      ∀ k < count_k p, owner (position true (k + 1)) = [1, k]
    ```

- **There is no combinational loop.** A function `rank` must exist that gives each bit a number,
  larger than those of the bits its driver reads. Around a loop, the numbers would have to grow
  forever:

    ```lean
    ∃ rank : Nat → Nat,
      ∀ k < count_k p, rank (position true k) < rank (position true (k + 1))
    ```

Whoever proves the objective gives both functions. For `chain`, `owner` maps `0` to `#!lean [0]`
and any other `e` to `#!lean [1, e - 1]`, and `rank` is the identity.

## Packages

A module may use the enumerations and the functions of a package. Those that the translated modules
use become definitions of a Lean module of their own, `Gen/<package>.lean`, which the modules
import. The members of an enumeration are constants, and a function is a Lean function:

```sv
package pkg;
  typedef enum logic {TRAILING = 1'b0, LEADING = 1'b1} mode_e;

  function automatic integer unsigned idx_width(input integer unsigned n);
    return (n > 32'd1) ? unsigned'($clog2(n)) : 32'd1;
  endfunction
endpackage
```

```lean
namespace Gen.pkg

def LEADING : BitVec 1 :=
  1#1

def idx_width (n : BitVec 32) : BitVec 32 :=
  Op.mux (Op.ult (Op.const 32 1) n) (Op.clog2 n) (Op.const 32 1)

end Gen.pkg
```

The other items of the package are not translated, and may be of kinds that sv2lean does not
support, such as structures. The AST of the package, in `ir/<package>.json`, has all of its items,
and says why an item is not supported.

A parameter of an enumeration type is a `#!lean BitVec` of its base type, so in Lean it ranges over all
values of that type, also those without a name. As in SV, nothing stops a parent from giving such
a value. If a module does not support them, its assumptions must exclude them.
