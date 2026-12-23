/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import SVCore
import ASIClib.Machine

/-!
# The counter fixture as ASIClib machines

The hand translation of `fixture_counter` and its spec, with the
asynchronous reset as a projection of the register in a cycle with `rst_ni` low.
-/

namespace SVCoreTests.Counter

open SVCore

structure Params where
  Width : BitVec 32

def rangeWidth (msb lsb : BitVec 32) : Nat := (msb.toInt - lsb.toInt).natAbs + 1
def qW (p : Params) : Nat := rangeWidth (p.Width - 1) 0           -- [Width-1:0]
def l1 (p : Params) : Nat := max (max (qW p) 1) (qW p)            -- context of `q + 1'b1`
def repN (p : Params) : Nat := p.Width.toNat                      -- count of {Width{1'b1}}

def Legal (p : Params) : Prop := 0#32 < p.Width ∧ p.Width ≤ 0x7FFFFFFF#32

structure Inputs where
  rst_ni : BitVec 1
  clr_i : BitVec 1
  en_i : BitVec 1
  deriving DecidableEq, Repr

/-- The outputs `(q_o, wrap_o)`. -/
abbrev Outputs (p : Params) := BitVec (qW p) × BitVec 1

/-- The register as the asynchronous reset holds it in this cycle. -/
def held (p : Params) (q : BitVec (qW p)) (rst_ni : BitVec 1) : BitVec (qW p) :=
  Op.mux (Op.not rst_ni) (Op.const (qW p) 0) q

/-- The RTL's next state:
```
if (!rst_ni) q_q <= '0; else if (clr_i) q_q <= '0; else if (en_i) q_q <= q_q + 1'b1;
``` -/
def dutNext (p : Params) (q : BitVec (qW p)) (rst_ni clr_i en_i : BitVec 1) : BitVec (qW p) :=
  Op.mux (Op.not rst_ni) (Op.const (qW p) 0) <|
  Op.mux clr_i (Op.const (qW p) 0) <|
  Op.mux en_i (Op.resize (qW p) (Op.add (Op.resize (l1 p) q) (Op.resize (l1 p) (Op.const 1 1)))) q

/-- The RTL's outputs: `q_o = q_q; wrap_o = en_i && !clr_i && (q_q == '1)`. -/
def dutOut (p : Params) (q : BitVec (qW p)) (rst_ni clr_i en_i : BitVec 1) :
    BitVec (qW p) × BitVec 1 :=
  let q_q := held p q rst_ni
  (q_q, Op.and (Op.and en_i (Op.not clr_i)) (Op.eq q_q (Op.const (qW p) (2 ^ qW p - 1))))

/-- The spec's `Max = {Width{1'b1}}`. -/
def max_ (p : Params) : BitVec (qW p) :=
  Op.resize (qW p) (Op.replicate (repN p) (Op.const 1 1))

/-- The spec's next state:
```
if (!rst_ni) count <= '0; else if (clr_i) count <= '0;
else if (en_i) count <= (count == Max) ? '0 : count + 1'b1;
``` -/
def specNext (p : Params) (c : BitVec (qW p)) (rst_ni clr_i en_i : BitVec 1) : BitVec (qW p) :=
  Op.mux (Op.not rst_ni) (Op.const (qW p) 0) <|
  Op.mux clr_i (Op.const (qW p) 0) <|
  Op.mux en_i
    (Op.resize (qW p) (Op.mux (Op.eq c (max_ p)) (Op.const (l1 p) 0)
                              (Op.add (Op.resize (l1 p) c) (Op.resize (l1 p) (Op.const 1 1)))))
    c

/-- The spec's outputs: `q_o = count; wrap_o = en_i && !clr_i && count == Max`. -/
def specOut (p : Params) (c : BitVec (qW p)) (rst_ni clr_i en_i : BitVec 1) :
    BitVec (qW p) × BitVec 1 :=
  let count := held p c rst_ni
  (count, Op.and (Op.and en_i (Op.not clr_i)) (Op.eq count (max_ p)))

/-- A machine from a next-state and an output function. -/
def machine (p : Params)
    (next : BitVec (qW p) → BitVec 1 → BitVec 1 → BitVec 1 → BitVec (qW p))
    (out : BitVec (qW p) → BitVec 1 → BitVec 1 → BitVec 1 → BitVec (qW p) × BitVec 1) :
    ASIClib.Machine (BitVec (qW p)) Inputs (Outputs p) where
  step s i := next s i.rst_ni i.clr_i i.en_i
  out s i := out s i.rst_ni i.clr_i i.en_i

def dut (p : Params) := machine p (dutNext p) (dutOut p)
def spec (p : Params) := machine p (specNext p) (specOut p)

end SVCoreTests.Counter
