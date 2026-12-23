/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import Gen.cc_binary_to_gray
import Gen.cc_binary_to_gray_spec
import Gen.fixture_counter
import Gen.fixture_counter_spec
import SVCoreTests.BinaryToGray
import SVCoreTests.Counter

/-!
# The translator regenerates the hand translations

`tests/test_regen_hand.py` translates `cc_binary_to_gray`, its spec and the counter fixture
from their SV sources and builds this module against the result. Each theorem states that a
generated function is the same as the hand translation (`SVCoreTests`), for
every value of the parameters, every input and every choice; the kernel checks it.

The generated widths are irreducible, so that Lean does not unfold them while it elaborates
the generated structures; here they are unfolded to compare them with the hand-written ones.
-/

open SVCore

attribute [local semireducible] Gen.cc_binary_to_gray.W_a_i Gen.cc_binary_to_gray.W_a_ext
  Gen.cc_binary_to_gray.W_a_ext_sel Gen.cc_binary_to_gray_spec.W_a_i
  Gen.fixture_counter.W_q_o Gen.fixture_counter_spec.W_Max

namespace RegenHand

section BinaryToGray
open SVCoreTests.BinaryToGray

theorem gray_dut (p : Params) (a : BitVec (aW p)) :
    (Gen.cc_binary_to_gray.run ⟨p.Width⟩ ⟨a⟩ ⟨⟩).out.z_o = dut p a := rfl

theorem gray_spec (p : Params) (a z0 : BitVec (aW p)) :
    (Gen.cc_binary_to_gray_spec.run ⟨p.Width⟩ ⟨a⟩ ⟨z0⟩).out.z_o = spec p a z0 := rfl

end BinaryToGray

section Counter
open SVCoreTests.Counter

theorem counter_next (p : Params) (q : BitVec (qW p)) (r c e : BitVec 1) :
    Gen.fixture_counter.next ⟨p.Width⟩ q r c e =
      dutNext p q r c e := rfl

theorem counter_output (p : Params) (q : BitVec (qW p)) (r c e : BitVec 1) :
    Gen.fixture_counter.output ⟨p.Width⟩ q r c e =
      dutOut p q r c e := rfl

theorem counter_spec_next (p : Params) (q : BitVec (qW p)) (r c e : BitVec 1) :
    Gen.fixture_counter_spec.next ⟨p.Width⟩ q r c e =
      specNext p q r c e := rfl

theorem counter_spec_output (p : Params) (q : BitVec (qW p)) (r c e : BitVec 1) :
    Gen.fixture_counter_spec.output ⟨p.Width⟩ q r c e =
      specOut p q r c e := rfl

end Counter

end RegenHand
