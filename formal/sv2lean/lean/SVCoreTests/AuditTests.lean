/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import SVCoreTests.BinaryToGrayProof
import SVCoreTests.CounterProof
import ASIClib.Audit

/-!
# What the pure audit accepts and rejects (upstream ASIClib)

The audit cases. This module holds a `sorry` and an axiom on purpose;
nothing may import it.
-/

namespace SVCoreTests.AuditTests

open SVCoreTests

def GrayProposition : Prop :=
  ∀ p : BinaryToGray.Params, BinaryToGray.Legal p →
    ∀ a z0 : BitVec (BinaryToGray.aW p), BinaryToGray.dut p a = BinaryToGray.spec p a z0

def CounterProposition : Prop :=
  ∀ p : Counter.Params, Counter.Legal p → ∀ stim : Nat → Counter.Inputs,
    (stim 0).rst_ni = 0#1 → ∀ c0 a0 : BitVec (Counter.qW p), ∀ n,
      (Counter.dut p).outAt stim c0 n = (Counter.spec p).outAt stim a0 n

theorem gray : GrayProposition := BinaryToGray.conformance
theorem counter : CounterProposition := Counter.conformance

/-- info: ASICLIB_AUDIT_OK SVCoreTests.AuditTests.gray compiled=false axioms=[Classical.choice,Quot.sound,propext] -/
#guard_msgs in #asiclib_audit_pure gray : GrayProposition

/-- info: ASICLIB_AUDIT_OK SVCoreTests.AuditTests.counter compiled=false axioms=[Classical.choice,Quot.sound,propext] -/
#guard_msgs in #asiclib_audit_pure counter : CounterProposition

/-- warning: declaration uses `sorry` -/
#guard_msgs in theorem bad_sorry : GrayProposition := by sorry

/-- error: asiclib audit failed: theorem 'SVCoreTests.AuditTests.bad_sorry' depends on sorryAx -/
#guard_msgs in #asiclib_audit_pure bad_sorry : GrayProposition

axiom cheat : GrayProposition
theorem bad_axiom : GrayProposition := cheat

/-- error: asiclib audit failed: theorem 'SVCoreTests.AuditTests.bad_axiom' depends on unapproved axiom 'SVCoreTests.AuditTests.cheat' -/
#guard_msgs in #asiclib_audit_pure bad_axiom : GrayProposition

theorem bad_native : BinaryToGray.dut ⟨3#32⟩ 5 = BinaryToGray.spec ⟨3#32⟩ 5 0 := by
  native_decide

/-- error: asiclib audit failed: theorem 'SVCoreTests.AuditTests.bad_native' depends on compiled-evaluation axiom 'SVCoreTests.AuditTests.bad_native._native.native_decide.ax_1_1' (disallowed in pure mode) -/
#guard_msgs in
#asiclib_audit_pure bad_native : BinaryToGray.dut ⟨3#32⟩ 5 = BinaryToGray.spec ⟨3#32⟩ 5 0

theorem weaker : ∀ p : BinaryToGray.Params, BinaryToGray.Legal p →
    ∀ a : BitVec (BinaryToGray.aW p), BinaryToGray.dut p a = BinaryToGray.spec p a 0 :=
  fun p hp a => BinaryToGray.conformance p hp a 0

/--
error: asiclib audit failed: theorem 'SVCoreTests.AuditTests.weaker' type mismatch
  actual:   ∀ (p : BinaryToGray.Params),
    BinaryToGray.Legal p → ∀ (a : BitVec (BinaryToGray.aW p)), BinaryToGray.dut p a = BinaryToGray.spec p a 0
  expected: GrayProposition
-/
#guard_msgs (whitespace := lax) in #asiclib_audit_pure weaker : GrayProposition

end SVCoreTests.AuditTests
