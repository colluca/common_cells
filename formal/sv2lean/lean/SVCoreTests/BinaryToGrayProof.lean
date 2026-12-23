/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import SVCoreTests.BinaryToGray

/-!
# Proof that the `cc_binary_to_gray` families agree for every legal `Width`

The proof of the Lean-MLIR spike, ported: the same width facts, loop invariant and bit-level argument; the
framework lemmas of the Lean-MLIR version (the loop body's denotation, the loop's result)
are definitional here.
-/

namespace SVCoreTests.BinaryToGray

open SVCore

theorem widths (p : Params) (hp : Legal p) :
    aW p = p.Width.toNat ∧ extW p = p.Width.toNat + 1 ∧ selW p = p.Width.toNat ∧
    ctxW p = p.Width.toNat ∧ loopCount p = p.Width.toNat ∧ p.Width.toNat < 2 ^ 31 := by
  obtain ⟨h0, h1⟩ := hp
  have hlt : 0 < p.Width.toNat := by simpa [BitVec.lt_def] using h0
  have hle : p.Width.toNat ≤ 0x7FFFFFFF := by simpa [BitVec.le_def] using h1
  have hsub : (p.Width - 1#32).toNat = p.Width.toNat - 1 := by
    rw [BitVec.toNat_sub]; simp; omega
  simp only [aW, extW, selW, ctxW, loopCount, rangeWidth, BitVec.toInt_eq_toNat_cond]
  simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try split) <;> omega

/-- One iteration of the spec's loop, as the spec states its body. -/
def step (p : Params) (a : BitVec (aW p)) (k : Nat) (s : BitVec 1 × BitVec (aW p)) :
    BitVec 1 × BitVec (aW p) :=
  let b := Op.bitRead true a (BitVec.ofNat 32 k)
  let pos : BitVec 1 := if s.1.getLsbD 0 then ~~~b else b
  (if pos.getLsbD 0 then ~~~s.1 else s.1, Op.bitWrite true s.2 (BitVec.ofNat 32 k) pos)

theorem spec_eq (p : Params) (a z0 : BitVec (aW p)) :
    spec p a z0 = (forDownLoop (step p a) (loopCount p) (0#1, z0)).2 := rfl

theorem toInt_ofNat_32 (k : Nat) (hk : k < 2 ^ 31) : (BitVec.ofNat 32 k).toInt = k := by
  rw [BitVec.toInt_eq_toNat_cond]; simp; split <;> omega

theorem getLsbD_setBit {w : Nat} (x : BitVec w) (k i : Nat) (b : Bool) (hi : i < w) :
    (setBit x k b).getLsbD i = if i = k then b else x.getLsbD i := by
  unfold setBit
  by_cases h : i = k
  · subst h; cases b <;> simp [hi]
  · cases b <;> simp [hi, h]

theorem step_eq (p : Params) (n : Nat) (hk : n < 2 ^ 31) (z a : BitVec (aW p)) :
    step p a n (BitVec.ofBool (a.getLsbD (n + 1)), z) =
      (BitVec.ofBool (a.getLsbD n), setBit z n (a.getLsbD n ^^ a.getLsbD (n + 1))) := by
  simp only [step, Op.bitRead, Op.bitWrite, indexPos, toInt_ofNat_32 n hk]
  cases h1 : a.getLsbD (n + 1) <;> cases h2 : a.getLsbD n <;> simp_all

theorem loop_inv (p : Params) (hp : Legal p) (a : BitVec (aW p)) :
    ∀ n, n ≤ aW p → ∀ z : BitVec (aW p),
      (forDownLoop (step p a) n (BitVec.ofBool (a.getLsbD n), z)).1 = BitVec.ofBool (a.getLsbD 0) ∧
      ∀ i, i < aW p → (forDownLoop (step p a) n (BitVec.ofBool (a.getLsbD n), z)).2.getLsbD i =
        if i < n then (a.getLsbD i ^^ a.getLsbD (i + 1)) else z.getLsbD i := by
  obtain ⟨hA, -, -, -, -, hW⟩ := widths p hp
  intro n
  induction n with
  | zero => intro _ z; exact ⟨rfl, fun i _ => by simp [forDownLoop]⟩
  | succ n ih =>
    intro hn z
    rw [forDownLoop, step_eq p n (by omega)]
    obtain ⟨h1, h2⟩ := ih (by omega) _
    refine ⟨h1, fun i hi => ?_⟩
    rw [h2 i hi, getLsbD_setBit _ _ _ _ hi]
    by_cases hin : i < n
    · simp [hin, show i < n + 1 by omega]
    · by_cases hie : i = n
      · subst hie; simp
      · simp [hin, hie, show ¬ i < n + 1 by omega]

/-- **Conformance, for every legal `Width`**, every input and every undefined `z0`. -/
theorem conformance (p : Params) (hp : Legal p) (a z0 : BitVec (aW p)) :
    dut p a = spec p a z0 := by
  obtain ⟨hA, hE, hS, hC, hL, -⟩ := widths p hp
  have h0 : (0#1 : BitVec 1) = BitVec.ofBool (a.getLsbD (loopCount p)) := by
    rw [BitVec.getLsbD_of_ge a _ (by omega)]; rfl
  obtain ⟨-, hbits⟩ := loop_inv p hp a (loopCount p) (by omega) z0
  rw [spec_eq, h0]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < loopCount p := by omega
  rw [hbits i hi]
  simp only [hi', ↓reduceIte]
  simp only [dut, Op.resize, Op.xor, Op.slice, Op.concat, Op.const, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hA, hC, hS, hE]
  by_cases h : i + 1 < p.Width.toNat
  · simp [show i < p.Width.toNat by omega, h, Nat.add_comm 1 i]
  · have : a.getLsbD (i + 1) = false := BitVec.getLsbD_of_ge a _ (by omega)
    simp [show i < p.Width.toNat by omega, h, Nat.add_comm 1 i, this]

theorem legal_nonempty : ∃ p, Legal p := ⟨⟨1#32⟩, by decide⟩

end SVCoreTests.BinaryToGray
