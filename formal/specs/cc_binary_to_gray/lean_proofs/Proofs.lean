/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import Propositions
import SVCore.Lemmas

/-!
# `cc_binary_to_gray`: its obligations, for every legal `Width`

Proofs of the propositions that `pulp-formal prepare cc_binary_to_gray --backend sv2lean` generates,
from the RTL, the canonical spec and the harnesses of pulp-formal. `Width` ranges over its
declared type, `int unsigned` (`BitVec 32`), restricted only by the spec's parameter-only
assumption `legal_width: Width > 0 && Width <= 32'h7FFF_FFFF`.

The argument is that of the hand translation (`SVCoreTests.BinaryToGrayProof`), on the
generated programs: under the legality every width is `Width`, the RTL computes bit `k` as
`a[k] ^ a[k+1]`, and so does the spec's loop, whatever the undefined initial value of `z_o`.
-/

open SVCore

namespace Proofs

/-- The legality of the spec, as bounds on `Width`. -/
theorem legal_iff (w : BitVec 32) :
    Gen.cc_binary_to_gray_spec.prop.legal_width ⟨w⟩ = 1#1 ↔ 0 < w.toNat ∧ w.toNat < 2 ^ 31 := by
  simp only [Gen.cc_binary_to_gray_spec.prop.legal_width, Op.and, Op.ult, Op.ule, Op.const]
  have hz : (BitVec.ofNat 32 0).toNat = 0 := rfl
  have hm : (BitVec.ofNat 32 2147483647).toNat = 2147483647 := rfl
  simp only [BitVec.ult, BitVec.ule, hz, hm]
  by_cases a : 0 < w.toNat <;> by_cases b : w.toNat ≤ 2147483647 <;>
    simp [a, b] <;> omega

section Dut
open Gen.cc_binary_to_gray

theorem dut_widths (r : Params) (h0 : 0 < r.Width.toNat) (h1 : r.Width.toNat < 2 ^ 31) :
    W_a_i r = r.Width.toNat ∧ W_a_ext r = r.Width.toNat + 1 ∧
      W_a_ext_sel r = r.Width.toNat := by
  refine ⟨?_, ?_, ?_⟩
  · unfold W_a_i msb_a_i; exact rangeWidth_sub_one h0 h1
  · unfold W_a_ext; exact rangeWidth_self_zero h1
  · unfold W_a_ext_sel; exact rangeWidth_self_one h0 h1

theorem dut_wf (r : Params) (h0 : 0 < r.Width.toNat) (h1 : r.Width.toNat < 2 ^ 31) : wf r :=
  partSelectOk_self_one h0 h1

/-- The RTL computes bit `k` of the Gray code as `a[k] ^ a[k+1]`. -/
theorem dut_getLsbD (r : Params) (h0 : 0 < r.Width.toNat) (h1 : r.Width.toNat < 2 ^ 31)
    (a : BitVec (W_a_i r)) (k : Nat) (hk : k < W_a_i r) :
    (run r ⟨a⟩ ⟨⟩).out.z_o.getLsbD k = (a.getLsbD k ^^ a.getLsbD (k + 1)) := by
  obtain ⟨hA, hE, hS⟩ := dut_widths r h0 h1
  rw [run]
  simp only [Op.resize, Op.xor, Op.slice, Op.concat, Op.const, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hA, hE, hS,
    Nat.max_self]
  rw [hA] at hk
  by_cases h : k + 1 < r.Width.toNat
  · simp [hk, h, Nat.add_comm 1 k]
  · have : a.getLsbD (k + 1) = false := BitVec.getLsbD_of_ge a _ (by omega)
    simp [hk, h, Nat.add_comm 1 k, this]

end Dut

section Spec
open Gen.cc_binary_to_gray_spec

theorem spec_widths (q : Params) (h0 : 0 < q.Width.toNat) (h1 : q.Width.toNat < 2 ^ 31) :
    W_a_i q = q.Width.toNat ∧ count_k q = q.Width.toNat := by
  refine ⟨?_, ?_⟩
  · unfold W_a_i msb_a_i; exact rangeWidth_sub_one h0 h1
  · unfold count_k msb_a_i; exact forDownCount_sub_one h0 h1

theorem spec_wf (q : Params) (h0 : 0 < q.Width.toNat) (h1 : q.Width.toNat < 2 ^ 31) : wf q := by
  obtain ⟨hA, hC⟩ := spec_widths q h0 h1
  refine ⟨?_, fun k hk => ?_⟩
  · unfold msb_a_i; exact rangeDesc_sub_one h0 h1
  · rw [hC] at hk
    exact inRange_ofNat_32 (by rw [hA]; exact hk) (by rw [hA]; omega)

/-- One iteration of the spec's loop, as the spec states its body. -/
def step (q : Params) (a : BitVec (W_a_i q)) (k : Nat) (s : BitVec 1 × BitVec (W_a_i q)) :
    BitVec 1 × BitVec (W_a_i q) :=
  let b := Op.bitRead true a (BitVec.ofNat 32 k)
  let pos : BitVec 1 := if s.1.getLsbD 0 then ~~~b else b
  (if pos.getLsbD 0 then ~~~s.1 else s.1, Op.bitWrite true s.2 (BitVec.ofNat 32 k) pos)

theorem spec_eq (q : Params) (a z : BitVec (W_a_i q)) :
    (run q ⟨a⟩ ⟨z⟩).out.z_o = (forDownLoop (step q a) (count_k q) (0#1, z)).2 := rfl

theorem step_eq (q : Params) (n : Nat) (hn : n < 2 ^ 31) (z a : BitVec (W_a_i q)) :
    step q a n (BitVec.ofBool (a.getLsbD (n + 1)), z) =
      (BitVec.ofBool (a.getLsbD n), setBit z n (a.getLsbD n ^^ a.getLsbD (n + 1))) := by
  simp only [step, bitRead_ofNat_32 a n hn, bitWrite_ofNat_32 z n hn]
  cases h1 : a.getLsbD (n + 1) <;> cases h2 : a.getLsbD n <;> simp_all

theorem loop_inv (q : Params) (hW : W_a_i q < 2 ^ 31) (a : BitVec (W_a_i q)) :
    ∀ n, n ≤ W_a_i q → ∀ z : BitVec (W_a_i q),
      (forDownLoop (step q a) n (BitVec.ofBool (a.getLsbD n), z)).1 =
        BitVec.ofBool (a.getLsbD 0) ∧
      ∀ i, i < W_a_i q →
        (forDownLoop (step q a) n (BitVec.ofBool (a.getLsbD n), z)).2.getLsbD i =
          if i < n then (a.getLsbD i ^^ a.getLsbD (i + 1)) else z.getLsbD i := by
  intro n
  induction n with
  | zero => intro _ z; exact ⟨rfl, fun i _ => by simp [forDownLoop]⟩
  | succ n ih =>
    intro hn z
    rw [forDownLoop, step_eq q n (by omega)]
    obtain ⟨h1, h2⟩ := ih (by omega) _
    refine ⟨h1, fun i hi => ?_⟩
    rw [h2 i hi, getLsbD_setBit _ _ _ _ hi]
    by_cases hin : i < n
    · simp [hin, show i < n + 1 by omega]
    · by_cases hie : i = n
      · subst hie; simp
      · simp [hin, hie, show ¬ i < n + 1 by omega]

/-- The spec computes bit `k` as `a[k] ^ a[k+1]`, whatever the undefined initial `z_o`. -/
theorem spec_getLsbD (q : Params) (h0 : 0 < q.Width.toNat) (h1 : q.Width.toNat < 2 ^ 31)
    (a z : BitVec (W_a_i q)) (k : Nat) (hk : k < W_a_i q) :
    (run q ⟨a⟩ ⟨z⟩).out.z_o.getLsbD k = (a.getLsbD k ^^ a.getLsbD (k + 1)) := by
  obtain ⟨hA, hC⟩ := spec_widths q h0 h1
  have h0' : (0#1 : BitVec 1) = BitVec.ofBool (a.getLsbD (count_k q)) := by
    rw [BitVec.getLsbD_of_ge a _ (by omega)]; rfl
  obtain ⟨-, hbits⟩ := loop_inv q (by omega) a (count_k q) (by omega) z
  rw [spec_eq, h0', hbits k hk]
  simp [show k < count_k q by omega]

end Spec

/-! ## The propositions -/

theorem domain : Propositions.domain := by
  intro p hl
  obtain ⟨h0, h1⟩ := (legal_iff p.Width).mp hl
  exact ⟨spec_wf _ h0 h1, ⟨0⟩, ⟨0⟩, rfl⟩

/-- `Width = 1` is legal, and `domain` gives it an input. -/
theorem legal_nonempty : Propositions.legal_nonempty :=
  have h : Gen.pf_domain.prop.i_spec.legal_width ⟨1#32⟩ = 1#1 := by decide
  ⟨⟨1#32⟩, h, domain _ h⟩

theorem domain_determinism : Propositions.domain_determinism := by
  intro p hl
  obtain ⟨h0, h1⟩ := (legal_iff p.Width).mp hl
  exact ⟨⟨spec_wf _ h0 h1, spec_wf _ h0 h1⟩, hl⟩

theorem determinism : Propositions.determinism := by
  intro p ⟨hl, _⟩
  obtain ⟨h0, h1⟩ := (legal_iff p.Width).mp hl
  refine ⟨⟨spec_wf _ h0 h1, spec_wf _ h0 h1⟩, fun i c => ?_⟩
  show (Gen.pf_determinism.run p i c).prop.pf_outputs_equal = 1#1
  rw [Gen.pf_determinism.run]
  simp only [Op.eq, Op.resize]
  rw [ofBool_beq_eq_one]
  obtain ⟨hA, -⟩ := spec_widths (Gen.pf_determinism.i_a.params p) h0 h1
  obtain ⟨hB, -⟩ := spec_widths (Gen.pf_determinism.i_b.params p) h0 h1
  have hT : Gen.pf_determinism.W_in_a_i p = p.Width.toNat := by
    unfold Gen.pf_determinism.W_in_a_i Gen.pf_determinism.msb_in_a_i
    exact rangeWidth_sub_one h0 h1
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [hT] at hk
  simp only [BitVec.getLsbD_setWidth]
  rw [spec_getLsbD _ h0 h1 _ _ k (by rw [hA]; exact hk),
    spec_getLsbD _ h0 h1 _ _ k (by rw [hB]; exact hk)]
  simp only [BitVec.getLsbD_setWidth, Gen.pf_determinism.i_a.params,
    Gen.pf_determinism.i_b.params]

theorem conformance : Propositions.conformance := by
  intro p hl
  obtain ⟨h0, h1⟩ := (legal_iff p.Width).mp hl
  refine ⟨⟨dut_wf _ h0 h1, spec_wf _ h0 h1⟩, fun i c => ?_⟩
  show (Gen.pf_conformance.run p i c).prop.pf_equal_z_o = 1#1
  rw [Gen.pf_conformance.run]
  simp only [Op.eq, Op.resize]
  rw [ofBool_beq_eq_one]
  obtain ⟨hD, -, -⟩ := dut_widths (Gen.pf_conformance.i_dut.params p) h0 h1
  obtain ⟨hS, -⟩ := spec_widths (Gen.pf_conformance.i_spec.params p) h0 h1
  have hT : Gen.pf_conformance.W_in_a_i p = p.Width.toNat := by
    unfold Gen.pf_conformance.W_in_a_i Gen.pf_conformance.msb_in_a_i
    exact rangeWidth_sub_one h0 h1
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [hT] at hk
  simp only [BitVec.getLsbD_setWidth]
  rw [dut_getLsbD _ h0 h1 _ k (by rw [hD]; exact hk),
    spec_getLsbD _ h0 h1 _ _ k (by rw [hS]; exact hk)]
  have hD' := (dut_widths ⟨p.Width⟩ h0 h1).1
  have hS' := (spec_widths ⟨p.Width⟩ h0 h1).1
  simp only [BitVec.getLsbD_setWidth, Gen.pf_conformance.i_dut.params,
    Gen.pf_conformance.i_spec.params, hD', hS', hT]

end Proofs
