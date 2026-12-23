/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import SVCoreTests.Counter

/-!
# Proof that the counter machines agree for every legal `Width`

The proof of the Lean-MLIR spike, ported.
-/

namespace SVCoreTests.Counter

open SVCore

theorem widths (p : Params) (hp : Legal p) :
    qW p = p.Width.toNat ∧ l1 p = p.Width.toNat ∧ repN p = p.Width.toNat := by
  obtain ⟨h0, h1⟩ := hp
  have hlt : 0 < p.Width.toNat := by simpa [BitVec.lt_def] using h0
  have hle : p.Width.toNat ≤ 0x7FFFFFFF := by simpa [BitVec.le_def] using h1
  have hsub : (p.Width - 1#32).toNat = p.Width.toNat - 1 := by
    rw [BitVec.toNat_sub]; simp; omega
  have hq : qW p = p.Width.toNat := by
    simp only [qW, rangeWidth, BitVec.toInt_eq_toNat_cond]; simp; split <;> omega
  refine ⟨hq, ?_, rfl⟩
  simp only [l1, hq]; omega

theorem replicate_ones (q : Nat) : (BitVec.replicate q (1#1)).setWidth q = BitVec.allOnes q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, Nat.mod_one]

theorem allOnes_inc (q : Nat) : BitVec.allOnes q + (1#1).setWidth q = 0#q := by
  apply BitVec.eq_of_toNat_eq
  rcases q with _ | q
  · rfl
  · rw [BitVec.toNat_add, BitVec.toNat_allOnes, BitVec.toNat_setWidth]
    have h1 : (1#1).toNat % 2 ^ (q + 1) = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    rw [h1, Nat.sub_add_cancel (Nat.one_le_two_pow), Nat.mod_self]; rfl

theorem allOnes_const (q : Nat) : BitVec.ofNat q (2 ^ q - 1) = BitVec.allOnes q := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_allOnes]

theorem max_eq (p : Params) (hp : Legal p) :
    max_ p = BitVec.ofNat (qW p) (2 ^ qW p - 1) := by
  obtain ⟨hq, -, hr⟩ := widths p hp
  simp only [max_, Op.resize, Op.replicate, Op.const]
  rw [show repN p = qW p by omega, replicate_ones, allOnes_const]

theorem step_eq (p : Params) (hp : Legal p) (s : BitVec (qW p)) (i : Inputs) :
    (dut p).step s i = (spec p).step s i := by
  obtain ⟨hq, hl, -⟩ := widths p hp
  have hmax := max_eq p hp
  simp only [dut, spec, machine, dutNext, specNext, Op.mux, Op.not, Op.const, Op.resize, Op.add,
    Op.eq] at hmax ⊢
  simp only [hmax, allOnes_const]
  revert s
  rw [show l1 p = qW p by omega]
  generalize qW p = q
  intro s
  simp only [BitVec.setWidth_eq]
  by_cases hs : s = BitVec.allOnes q
  · subst hs; simp [allOnes_inc]
  · simp [hs]

theorem out_eq (p : Params) (hp : Legal p) (s : BitVec (qW p)) (i : Inputs) :
    (dut p).out s i = (spec p).out s i := by
  have hmax := max_eq p hp
  simp only [dut, spec, machine, dutOut, specOut, held, Op.mux, Op.not, Op.const, Op.and,
    Op.eq] at hmax ⊢
  simp only [hmax]

theorem reset_step (p : Params) (s s' : BitVec (qW p)) (i : Inputs) (h : i.rst_ni = 0#1) :
    (dut p).step s i = (dut p).step s' i := by
  simp [dut, machine, dutNext, h]

theorem reset_out (p : Params) (s s' : BitVec (qW p)) (i : Inputs) (h : i.rst_ni = 0#1) :
    (dut p).out s i = (dut p).out s' i := by
  simp [dut, machine, dutOut, held, h]

/-- **Trace conformance for every legal `Width`**, from independent arbitrary initial
registers, with reset asserted in cycle 0 and free afterwards. -/
theorem conformance (p : Params) (hp : Legal p) (stim : Nat → Inputs)
    (h0 : (stim 0).rst_ni = 0#1) (c0 a0 : BitVec (qW p)) (n : Nat) :
    (dut p).outAt stim c0 n = (spec p).outAt stim a0 n := by
  have hstate : ∀ k, (dut p).stateAt stim c0 (k + 1) = (spec p).stateAt stim a0 (k + 1) := by
    intro k
    induction k with
    | zero =>
      show (dut p).step c0 (stim 0) = (spec p).step a0 (stim 0)
      rw [reset_step p c0 a0 _ h0, step_eq p hp]
    | succ k ih =>
      rw [ASIClib.Machine.stateAt_succ, ASIClib.Machine.stateAt_succ (spec p), ih, step_eq p hp]
  cases n with
  | zero =>
    show (dut p).out c0 (stim 0) = (spec p).out a0 (stim 0)
    rw [reset_out p c0 a0 _ h0, out_eq p hp]
  | succ k =>
    show (dut p).out ((dut p).stateAt stim c0 (k + 1)) (stim (k + 1)) =
      (spec p).out ((spec p).stateAt stim a0 (k + 1)) (stim (k + 1))
    rw [hstate k, out_eq p hp]

end SVCoreTests.Counter
