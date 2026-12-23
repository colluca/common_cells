/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import Gen.cc_binary_to_gray
import Gen.cc_binary_to_gray_spec

/-!
# Concrete evaluation of the generated `cc_binary_to_gray` programs

`tests/test_validation.py` builds this against the translator's output. Each `#guard`
evaluates the generated RTL and spec at a concrete `Width` on every input and fails the build
if one differs from the reflected Gray code `a ^ (a >> 1)`. This is testing, by compiled
evaluation; it proves nothing.
-/

namespace EvalGray

/-- The inputs on which the generated RTL, or the spec from the undefined initial value `z0`,
differs from the Gray code. -/
def mismatches (w z0 : Nat) : List Nat :=
  let p : Gen.cc_binary_to_gray.Params := ⟨BitVec.ofNat 32 w⟩
  let q : Gen.cc_binary_to_gray_spec.Params := ⟨BitVec.ofNat 32 w⟩
  (List.range (2 ^ w)).filter fun n =>
    let a := BitVec.ofNat (Gen.cc_binary_to_gray.W_a_i p) n
    let b := BitVec.ofNat (Gen.cc_binary_to_gray_spec.W_a_i q) n
    !((Gen.cc_binary_to_gray.run p ⟨a⟩ ⟨⟩).out.z_o.toNat == (a ^^^ (a >>> 1)).toNat &&
      (Gen.cc_binary_to_gray_spec.run q ⟨b⟩ ⟨BitVec.ofNat _ z0⟩).out.z_o.toNat ==
        (b ^^^ (b >>> 1)).toNat)

#guard [1, 2, 3].all fun w => mismatches w 0 == [] && mismatches w (2 ^ w - 1) == []
#guard mismatches 13 0 == [] && mismatches 13 5 == []

end EvalGray
