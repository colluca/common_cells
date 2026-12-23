/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import SVCore

/-!
# `cc_binary_to_gray` as a program family

The hand translation, with its widths and legality.
-/

namespace SVCoreTests.BinaryToGray

open SVCore

/-- `parameter int unsigned Width` -/
structure Params where
  Width : BitVec 32

/-- The bits of the SV range `[msb:lsb]`, bounds read as signed 32-bit values (as slang). -/
def rangeWidth (msb lsb : BitVec 32) : Nat := (msb.toInt - lsb.toInt).natAbs + 1

def aW (p : Params) : Nat := rangeWidth (p.Width - 1) 0           -- a_i, z_o: [Width-1:0]
def extW (p : Params) : Nat := rangeWidth p.Width 0               -- a_ext: [Width:0]
def selW (p : Params) : Nat := rangeWidth p.Width 1               -- a_ext[Width:1]
def ctxW (p : Params) : Nat := max (max (aW p) (selW p)) (aW p)   -- context of the `^`
/-- Iterations of `for (int k = int'(Width) - 1; k >= 0; k--)`. -/
def loopCount (p : Params) : Nat := ((p.Width - 1).toInt + 1).toNat

/-- `legal_width: assume (Width > 0 && Width <= 32'h7FFF_FFFF)`, unsigned comparisons. -/
def Legal (p : Params) : Prop := 0#32 < p.Width ∧ p.Width ≤ 0x7FFFFFFF#32

instance (p : Params) : Decidable (Legal p) := by unfold Legal; infer_instance

/-- The RTL:
```
logic [Width:0] a_ext;
assign a_ext = {1'b0, a_i};
assign z_o   = a_i ^ a_ext[Width:1];
``` -/
def dut (p : Params) (a_i : BitVec (aW p)) : BitVec (aW p) :=
  let a_ext := Op.resize (extW p) (Op.concat (Op.const 1 0) a_i)
  Op.resize (aW p)
    (Op.xor (Op.resize (ctxW p) a_i) (Op.resize (ctxW p) (Op.slice 1 (selW p) a_ext)))

/-- The spec's `always_comb` block; `z0` is `z_o`'s undefined value before the block:
```
mirrored = 1'b0;
for (int k = int'(Width) - 1; k >= 0; k--) begin
  pos_k  = mirrored ? ~a_i[k] : a_i[k];
  z_o[k] = pos_k;
  if (pos_k) mirrored = !mirrored;
end
``` -/
def spec (p : Params) (a_i z0 : BitVec (aW p)) : BitVec (aW p) :=
  (Op.forDown (loopCount p) (Op.const 1 0, z0) fun k state =>
    let mirrored := state.1
    let z_o := state.2
    let pos_k := Op.mux mirrored (Op.not (Op.bitRead true a_i k)) (Op.bitRead true a_i k)
    (Op.mux pos_k (Op.not mirrored) mirrored, Op.bitWrite true z_o k pos_k)).2

end SVCoreTests.BinaryToGray
