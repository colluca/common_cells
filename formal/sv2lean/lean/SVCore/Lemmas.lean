/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import SVCore

/-!
# Lemmas for proof authors

Facts about SVCore's operations and obligations, for the proofs of generated propositions.
They are proven here, checked by the kernel, and trusted for nothing: a proof module may use
them or not.

The common case is a width parameter `w : BitVec 32` (an `int unsigned`) with
`0 < w.toNat < 2^31`: then `[w-1:0]` has `w.toNat` bits, and so on.
-/

namespace SVCore

/-! ## 32-bit values read as `int` -/

theorem toInt_of_lt {w : BitVec 32} (h : w.toNat < 2 ^ 31) : w.toInt = w.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; simp; omega

theorem toNat_sub_one {w : BitVec 32} (h0 : 0 < w.toNat) : (w - 1#32).toNat = w.toNat - 1 := by
  rw [BitVec.toNat_sub]; simp; omega

theorem toInt_ofNat_32 (k : Nat) (hk : k < 2 ^ 31) : (BitVec.ofNat 32 k).toInt = k := by
  rw [BitVec.toInt_eq_toNat_cond]; simp; split <;> omega

/-! ## Ranges and loops of a width parameter -/

section Width
variable {w : BitVec 32} (h0 : 0 < w.toNat) (h1 : w.toNat < 2 ^ 31)
include h0 h1

/-- `[w-1:0]` has `w` bits. -/
theorem rangeWidth_sub_one : Op.rangeWidth (w - 1#32) 0#32 = w.toNat := by
  have := toNat_sub_one h0
  simp only [Op.rangeWidth, BitVec.toInt_eq_toNat_cond]; simp; split <;> omega

omit h0 in
/-- `[w:0]` has `w + 1` bits. -/
theorem rangeWidth_self_zero : Op.rangeWidth w 0#32 = w.toNat + 1 := by
  simp [Op.rangeWidth, toInt_of_lt h1]

/-- `[w:1]` has `w` bits. -/
theorem rangeWidth_self_one : Op.rangeWidth w 1#32 = w.toNat := by
  simp only [Op.rangeWidth, toInt_of_lt h1]; simp; omega

/-- `for (int k = w - 1; k >= 0; k--)` runs `w` times. -/
theorem forDownCount_sub_one : Op.forDownCount (w - 1#32) = w.toNat := by
  have := toNat_sub_one h0
  simp only [Op.forDownCount, BitVec.toInt_eq_toNat_cond]; simp; split <;> omega

/-- `[w-1:0]` descends. -/
theorem rangeDesc_sub_one : rangeDesc (w - 1#32) 0#32 := by
  have := toNat_sub_one h0
  simp only [rangeDesc, BitVec.toInt_eq_toNat_cond]; simp; split <;> omega

/-- `[w:1]` is a part-select of `[w:0]`. -/
theorem partSelectOk_self_one : partSelectOk w 0#32 w 1#32 := by
  simp only [partSelectOk, rangeDesc, toInt_of_lt h1]; simp; omega

end Width

/-! ## Dynamic reads and writes -/

theorem indexPos_ofNat_32 (k : Nat) (hk : k < 2 ^ 31) :
    indexPos 32 true (BitVec.ofNat 32 k) = some k := by
  simp [indexPos, toInt_ofNat_32 k hk]

/-- An `int` index `k` below the width selects bit `k`. -/
theorem inRange_ofNat_32 {w k : Nat} (hk : k < w) (hw : w ≤ 2 ^ 31) :
    inRange w 32 true (BitVec.ofNat 32 k) := by
  simp only [inRange, indexPos_ofNat_32 k (by omega)]; exact hk

/-- What `Op.bitRead` reads at an `int` index in range: the bit. -/
theorem bitRead_ofNat_32 {w : Nat} (x : BitVec w) (k : Nat) (hk : k < 2 ^ 31) :
    Op.bitRead true x (BitVec.ofNat 32 k) = BitVec.ofBool (x.getLsbD k) := by
  simp [Op.bitRead, indexPos_ofNat_32 k hk]

theorem bitWrite_ofNat_32 {w : Nat} (x : BitVec w) (k : Nat) (hk : k < 2 ^ 31) (b : BitVec 1) :
    Op.bitWrite true x (BitVec.ofNat 32 k) b = setBit x k (b.getLsbD 0) := by
  simp [Op.bitWrite, indexPos_ofNat_32 k hk]

theorem getLsbD_setBit {w : Nat} (x : BitVec w) (k i : Nat) (b : Bool) (hi : i < w) :
    (setBit x k b).getLsbD i = if i = k then b else x.getLsbD i := by
  unfold setBit
  by_cases h : i = k
  · subst h; cases b <;> simp [hi]
  · cases b <;> simp [hi, h]

/-! ## One-bit values -/

theorem ofBool_beq_eq_one {w : Nat} (x y : BitVec w) : BitVec.ofBool (x == y) = 1#1 ↔ x = y := by
  constructor
  · intro h
    cases hb : (x == y)
    · rw [hb] at h; exact absurd h (by decide)
    · exact beq_iff_eq.mp hb
  · intro h; subst h; simp

theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  rcases x with ⟨⟨v, hv⟩⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl <;> simp <;> rfl

end SVCore
