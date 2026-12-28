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

/-- The position that an `int` index selects. -/
theorem position_ofNat_32 (k : Nat) (hk : k < 2 ^ 31) : position true (BitVec.ofNat 32 k) = k := by
  simp [position, indexPos_ofNat_32 k hk]

/-- What `Op.bitRead` reads at an `int` index in range: the bit. -/
theorem bitRead_ofNat_32 {w : Nat} (x : BitVec w) (k : Nat) (hk : k < 2 ^ 31) :
    Op.bitRead true x (BitVec.ofNat 32 k) = BitVec.ofBool (x.getLsbD k) := by
  simp [Op.bitRead, indexPos_ofNat_32 k hk]

theorem bitWrite_ofNat_32 {w : Nat} (x : BitVec w) (k : Nat) (hk : k < 2 ^ 31) (b : BitVec 1) :
    Op.bitWrite true x (BitVec.ofNat 32 k) b = setBit x k (b.getLsbD 0) := by
  simp [Op.bitWrite, indexPos_ofNat_32 k hk]

/-- An unsigned index selects the bit of its value. -/
theorem bitRead_unsigned {w iw : Nat} (x : BitVec w) (i : BitVec iw) :
    Op.bitRead false x i = BitVec.ofBool (x.getLsbD i.toNat) := rfl

theorem bitWrite_unsigned {w iw : Nat} (x : BitVec w) (i : BitVec iw) (b : BitVec 1) :
    Op.bitWrite false x i b = setBit x i.toNat (b.getLsbD 0) := rfl

theorem inRange_unsigned {w iw : Nat} (i : BitVec iw) :
    inRange w iw false i ↔ i.toNat < w := Iff.rfl

theorem getLsbD_setBit {w : Nat} (x : BitVec w) (k i : Nat) (b : Bool) (hi : i < w) :
    (setBit x k b).getLsbD i = if i = k then b else x.getLsbD i := by
  unfold setBit
  by_cases h : i = k
  · subst h; cases b <;> simp [hi]
  · cases b <;> simp [hi, h]

/-- What `Op.elemRead` reads at an `int` index in range: the element. -/
theorem elemRead_ofNat_32 {n : Nat} (w : Nat) (x : BitVec n) (k : Nat) (hk : k < 2 ^ 31) :
    Op.elemRead w true x (BitVec.ofNat 32 k) = elemAt w x k := by
  simp [Op.elemRead, indexPos_ofNat_32 k hk]

theorem elemWrite_ofNat_32 {n w : Nat} (x : BitVec n) (k : Nat) (hk : k < 2 ^ 31)
    (v : BitVec w) : Op.elemWrite true x (BitVec.ofNat 32 k) v = setElem x k v := by
  simp [Op.elemWrite, indexPos_ofNat_32 k hk]

theorem getLsbD_setElem {n w : Nat} (x : BitVec n) (k i : Nat) (v : BitVec w) (hi : i < n) :
    (setElem x k v).getLsbD i =
      if k * w ≤ i ∧ i < k * w + w then v.getLsbD (i - k * w) else x.getLsbD i := by
  unfold setElem
  by_cases h1 : k * w ≤ i
  · by_cases h2 : i < k * w + w
    · have h3 : i - k * w < w := by omega
      simp [hi, h1, h2, h3, show ¬ i < k * w by omega]
    · have h3 : ¬ i - k * w < w := by omega
      simp [hi, h1, h2, h3, BitVec.getLsbD_of_ge v (i - k * w) (by omega)]
  · simp [hi, h1, show i < k * w by omega]

/-- The element just written, if it lies within the array. -/
theorem elemAt_setElem_self {n w : Nat} (x : BitVec n) (k : Nat) (v : BitVec w)
    (h : k * w + w ≤ n) : elemAt w (setElem x k v) k = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [elemAt, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_setElem _ _ _ _ (by omega), ite_eq_left (by omega)]
  congr 1; omega

/-- A write to an element leaves the others as they are. -/
theorem elemAt_setElem_ne {n w : Nat} (x : BitVec n) (k j : Nat) (v : BitVec w) (h : j ≠ k) :
    elemAt w (setElem x k v) j = elemAt w x j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [elemAt, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases hn : j * w + i < n
  · rw [getLsbD_setElem _ _ _ _ hn, ite_eq_right]
    rintro ⟨h1, h2⟩
    rcases Nat.lt_or_gt_of_ne h with h | h
    · have := Nat.mul_le_mul_right w (show j + 1 ≤ k from h)
      rw [Nat.add_mul] at this; omega
    · have := Nat.mul_le_mul_right w (show k + 1 ≤ j from h)
      rw [Nat.add_mul] at this; omega
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

/-! ## Loops that count up

A loop often writes one bit or element in each iteration. These lemmas give the value of such a
bit or element, which `get` reads from the state of the loop, without an induction. -/

/-- What no iteration changes keeps its value. -/
theorem forUpLoop_keep {α β : Type} (body : Nat → α → α) (get : α → β) (n : Nat) (s : α)
    (h : ∀ m, m < n → ∀ x, get (body m x) = get x) : get (forUpLoop body n s) = get s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forUpLoop, h n (by omega), ih fun m hm => h m (by omega)]

/-- What iteration `a` sets to `v`, and no later iteration changes, is `v`. -/
theorem forUpLoop_write {α β : Type} (body : Nat → α → α) (get : α → β) (n a : Nat) (s : α)
    (v : β) (ha : a < n) (hw : ∀ x, get (body a x) = v)
    (hk : ∀ m, a < m → m < n → ∀ x, get (body m x) = get x) :
    get (forUpLoop body n s) = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [forUpLoop]
    by_cases h : a = n
    · subst h; exact hw _
    · rw [hk n (by omega) (by omega)]
      exact ih (by omega) fun m h1 h2 => hk m h1 (by omega)

/-- An invariant of the loop: it holds of the initial state, and every iteration keeps it. -/
theorem forUpLoop_inv {α : Type} (body : Nat → α → α) (inv : Nat → α → Prop) (n : Nat) (s : α)
    (h0 : inv 0 s) (h : ∀ m, m < n → ∀ x, inv m x → inv (m + 1) (body m x)) :
    inv n (forUpLoop body n s) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact h n (by omega) _ (ih fun m hm => h m (by omega))

/-! ## Signals that generated logic drives from each other -/

/-- A solution of the equations `x = drive x` is the value of `Op.settle` for some choice of
its initial value, namely the solution itself. -/
theorem settle_of_solution {α : Type} (n : Nat) (drive : α → α) (x : α) (h : drive x = x) :
    Op.settle n x drive = x := by
  unfold Op.settle
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate, ih, h]

/-- An invariant of `Op.settle`: it holds of every initial value, and `drive` keeps it. -/
theorem settle_inv {α : Type} (n : Nat) (drive : α → α) (x : α) (inv : Nat → α → Prop)
    (h0 : inv 0 x) (h : ∀ m y, inv m y → inv (m + 1) (drive y)) :
    inv n (Op.settle n x drive) := by
  unfold Op.settle
  induction n with
  | zero => exact h0
  | succ n ih => exact h n _ ih

/-! ## Arithmetic on 32-bit indices

An index such as `2 ** l - 1 + k` is the 32-bit value of the same expression over `Nat`, as long
as no subtraction is negative. -/

theorem pow2_ofNat_32 (e : Nat) (he : e < 2 ^ 31) :
    Op.pow2 32 true (BitVec.ofNat 32 e) = BitVec.ofNat 32 (2 ^ e) := by
  simp only [Op.pow2, indexPos_ofNat_32 e he]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

theorem ofNat_sub_one_32 (n : Nat) (h0 : 0 < n) :
    BitVec.ofNat 32 n - 1#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]; omega

/-- `[n-1:0]` has `n` bits, also for `n = 2^31`, which is negative as an `int`. -/
theorem rangeWidth_ofNat_sub_one (n : Nat) (h0 : 0 < n) (h1 : n ≤ 2 ^ 31) :
    Op.rangeWidth (BitVec.ofNat 32 n - 1#32) 0#32 = n := by
  rw [ofNat_sub_one_32 n h0]
  simp only [Op.rangeWidth, toInt_ofNat_32 (n - 1) (by omega)]; simp; omega

theorem rangeDesc_ofNat_sub_one (n : Nat) (h0 : 0 < n) (h1 : n ≤ 2 ^ 31) :
    rangeDesc (BitVec.ofNat 32 n - 1#32) 0#32 := by
  rw [ofNat_sub_one_32 n h0]
  simp only [rangeDesc, toInt_ofNat_32 (n - 1) (by omega)]; simp

/-- `$clog2` of a number greater than 1 is the smallest `n` with `x <= 2^n`. -/
theorem clog2_spec {w : BitVec 32} (h : 1 < w.toNat) :
    0 < (Op.clog2 w).toNat ∧ (Op.clog2 w).toNat ≤ 32 ∧
      w.toNat ≤ 2 ^ (Op.clog2 w).toNat ∧ 2 ^ ((Op.clog2 w).toNat - 1) < w.toNat := by
  have h1 : Nat.log2 (w.toNat - 1) < 32 := (Nat.log2_lt (by omega)).mpr (by omega)
  have h2 : (Op.clog2 w).toNat = Nat.log2 (w.toNat - 1) + 1 := by
    unfold Op.clog2; rw [ite_eq_right (by omega)]; simp; omega
  have h3 := Nat.log2_self_le (n := w.toNat - 1) (by omega)
  have h4 := Nat.lt_log2_self (n := w.toNat - 1)
  rw [h2]
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [Nat.add_sub_cancel]; omega

/-! ## One-bit values -/

theorem ofBool_beq_eq_one {w : Nat} (x y : BitVec w) : BitVec.ofBool (x == y) = 1#1 ↔ x = y := by
  constructor
  · intro h
    cases hb : (x == y)
    · rw [hb] at h; exact absurd h (by decide)
    · exact beq_iff_eq.mp hb
  · intro h; subst h; simp

theorem ofBool_decide_eq_one (p : Prop) [Decidable p] :
    BitVec.ofBool (decide p) = 1#1 ↔ p := by
  by_cases h : p <;> simp [h]

theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  rcases x with ⟨⟨v, hv⟩⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl <;> simp <;> rfl

end SVCore
