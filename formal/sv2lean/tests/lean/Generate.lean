/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import Gen.chain
import Gen.two_drivers
import Gen.comb_loop
import Gen.beyond
import SVCore.Lemmas

/-! The modules of `sv/generate.sv`: the value of a chain of generated logic does not depend on
the value its bits have before they settle, its obligations hold, and those of the modules that
break the rules are false. -/

open SVCore

/-- The parity of `n`, from its bits. -/
def parity (n : Nat) : Nat := (List.range 6).foldl (fun s i => (s + (n >>> i)) % 2) 0

def chain (w n choice : Nat) : Nat :=
  (Gen.chain.run ⟨BitVec.ofNat 32 w⟩ ⟨BitVec.ofNat _ n⟩ ⟨BitVec.ofNat _ choice⟩).out.y.toNat

#guard [1, 2, 3, 6].all fun w => (List.range (2 ^ w)).all fun n =>
  [0, 1, 42, 127].all fun choice => chain w n choice == parity n

theorem chain_wf : Gen.chain.wf ⟨4#32⟩ := by
  unfold Gen.chain.wf Gen.chain.W_a Gen.chain.W_x
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · exact ⟨fun e => if e = 0 then [0] else [1, e - 1], by decide, by decide⟩
  · exact ⟨id, by decide⟩

theorem two_drivers_not_wf : ¬ Gen.two_drivers.wf ⟨2#32⟩ := by
  rintro ⟨-, -, -, owner, h1, h2⟩
  have a := h1 0 (by decide)
  have b := h2 0 (by decide)
  have : ([0, 0] : List Nat) = [1, 0] := a.symm.trans b
  exact absurd this (by decide)

theorem comb_loop_not_wf : ¬ Gen.comb_loop.wf ⟨2#32⟩ := by
  rintro ⟨-, -, -, -, rank, h⟩
  have a : rank 1 < rank 0 := h 0 (by decide)
  have b : rank 0 < rank 1 := h 1 (by decide)
  omega

theorem beyond_not_wf : ¬ Gen.beyond.wf ⟨2#32⟩ := by
  rintro ⟨-, -, h, -⟩
  have := h 1 (by decide)
  unfold Gen.beyond.W_a at this
  exact absurd this (by decide)
