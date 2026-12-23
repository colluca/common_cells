/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import SVCoreTests.BinaryToGray
import SVCoreTests.Counter

/-!
# Concrete evaluation of the program families

Each `#guard` evaluates a family at a concrete `Width` and fails the build if it is false.
This is testing, by compiled evaluation; it proves nothing, and the theorems do not use it.
-/

namespace SVCoreTests.Eval

section BinaryToGray
open SVCoreTests.BinaryToGray

/-- The inputs on which the RTL or the spec (from the undefined initial value `z0`) differs
from the reflected Gray code `a ^ (a >> 1)`, over all inputs. -/
def grayMismatches (w z0 : Nat) : List Nat :=
  let p : Params := ⟨BitVec.ofNat 32 w⟩
  (List.range (2 ^ aW p)).filter fun n =>
    let a := BitVec.ofNat (aW p) n
    let r := a ^^^ (a >>> 1)
    !(dut p a == r && spec p a (BitVec.ofNat (aW p) z0) == r)

-- Widths 1, 2, 3 and 13 (non-default and not a power of two), every input, two initial values.
#guard [1, 2, 3].all fun w => grayMismatches w 0 == [] && grayMismatches w (2 ^ w - 1) == []
#guard grayMismatches 13 0 == [] && grayMismatches 13 5 == []
-- The faithful widths at the edges of `int unsigned`, as slang elaborates them.
#guard aW ⟨0#32⟩ == 2 && aW ⟨0xFFFFFFFF#32⟩ == 3 && loopCount ⟨0#32⟩ == 0
-- `Width = 0` is outside the legal domain: the spec's loop never runs, so `z_o` keeps its
-- undefined value and the spec disagrees with the reference.
#guard grayMismatches 0 3 != []
#guard decide (Legal ⟨1#32⟩) && decide (Legal ⟨0x7FFFFFFF#32⟩) &&
  !decide (Legal ⟨0#32⟩) && !decide (Legal ⟨0x80000000#32⟩)

end BinaryToGray

section Counter
open SVCoreTests.Counter

/-- A deterministic pseudo-random stimulus, with reset asserted in cycle 0. -/
def stim (seed k : Nat) : Inputs :=
  let r := (seed * 1103515245 + k * 12345 + 7) / 65536
  if k = 0 then ⟨0#1, BitVec.ofNat 1 r, BitVec.ofNat 1 (r / 2)⟩
  else ⟨BitVec.ofNat 1 ((r / 4) % 9 != 0).toNat, BitVec.ofNat 1 ((r / 64) % 7 == 0).toNat,
    BitVec.ofNat 1 (r / 8)⟩

/-- A reference counter: the value and the outputs of cycle `n`. -/
def reference (w seed n : Nat) : Nat × Nat := Id.run do
  let mut q := 0
  for k in [0:n] do
    let i := stim seed k
    if i.rst_ni = 0#1 then q := 0
    else if i.clr_i = 1#1 then q := 0
    else if i.en_i = 1#1 then q := (q + 1) % 2 ^ w
  let i := stim seed n
  let q' := if i.rst_ni = 0#1 then 0 else q
  (q', if i.en_i = 1#1 && i.clr_i = 0#1 && q' = 2 ^ w - 1 then 1 else 0)

/-- The cycles where the RTL (from initial value `c0`) or the spec (from `a0`) differs from
the reference. -/
def counterMismatches (w seed c0 a0 cycles : Nat) : List Nat :=
  let p : Params := ⟨BitVec.ofNat 32 w⟩
  (List.range cycles).filter fun n =>
    let d := (dut p).outAt (stim seed) (BitVec.ofNat _ c0) n
    let s := (spec p).outAt (stim seed) (BitVec.ofNat _ a0) n
    let r := reference (qW p) seed n
    !(d.1.toNat == r.1 && d.2.toNat == r.2 && s.1.toNat == r.1 && s.2.toNat == r.2)

#guard [1, 2, 3, 5].all fun w => (List.range 4).all fun seed =>
  counterMismatches w seed 3 1 40 == []
-- `Width = 0` is outside the legal domain: `{0{1'b1}}` is empty, so the spec's `Max` is 0 and
-- RTL and spec disagree.
#guard (List.range 40).any fun n =>
  (dut ⟨0#32⟩).outAt (stim 1) 3 n != (spec ⟨0#32⟩).outAt (stim 1) 1 n

end Counter

end SVCoreTests.Eval
