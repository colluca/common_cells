/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/

/-!
# SVCore: SV's operations, and their meaning in Lean

SVCore is a subset of SystemVerilog defined in Lean. Its operations are SV's operations
on two-state packed vectors, one Lean function each, in the namespace `SVCore.Op`; the body of
each function is the meaning of the operation, a Lean term over `BitVec`. Most have an operator
in the source (`&`, `?:`, a select); a few SV applies implicitly, such as the width of a
declared range. sv2lean writes every
SV operation as one of these, never as a Lean term of its own, so the translation has two
separate steps that can be checked separately: sv2lean chooses the operations (SV to SVCore),
and this file says what they mean (SVCore to Lean).

A translated module is a Lean function `run` from the values of its inputs to the values of its
outputs, a family of such functions over its parameters. Besides the operations, it is made of
Lean's own constructs, which carry no meaning of SV: a procedural variable is a `let`, several
results (the state of a loop, the results of a module) are a right-nested tuple, a parameter is
a field of `Params`, and an instance is the `run` of the child applied to its parameters,
inputs and choices.

Every width is an explicit `Nat`, and every change of width is an explicit `resize` or
`sresize`: sv2lean computes SV's expression sizing and emits it.

This file is the trusted semantics of the translations: the operations, and at the end the
obligations under which they mean what SV means.
-/

namespace SVCore

/-- The bit position that index `i` (of `iw` bits, signed or not) selects, if it is one. -/
def indexPos (iw : Nat) (signed : Bool) (i : BitVec iw) : Option Nat :=
  if signed then (if 0 ≤ i.toInt then some i.toInt.toNat else none) else some i.toNat

/-- `x` with bit `k` set to `b`; no change if `k ≥ w`. -/
def setBit {w : Nat} (x : BitVec w) (k : Nat) (b : Bool) : BitVec w :=
  (x &&& ~~~(BitVec.twoPow w k)) ||| (if b then BitVec.twoPow w k else 0)

/-- `n` iterations of `body`, the index going down from `n - 1` to `0`. -/
def forDownLoop {α : Type} (body : Nat → α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => forDownLoop body n (body n s)

/-- `n` iterations of `body`, the index going up from `0` to `n - 1`. -/
def forUpLoop {α : Type} (body : Nat → α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => body n (forUpLoop body n s)

/-- `f` applied `n` times to `init`. -/
def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, s => s
  | n + 1, s => f (iterate f n s)

/-- Element `k` of `x`, seen as an array of elements of `w` bits, element 0 in the least
significant bits. Bits beyond `x` read as 0. -/
def elemAt {n : Nat} (w : Nat) (x : BitVec n) (k : Nat) : BitVec w := x.extractLsb' (k * w) w

/-- `x` with element `k`, of `w` bits, set to `v`; the bits beyond `x` are dropped. -/
def setElem {n w : Nat} (x : BitVec n) (k : Nat) (v : BitVec w) : BitVec n :=
  (x &&& ~~~((BitVec.allOnes w).setWidth n <<< (k * w))) ||| (v.setWidth n <<< (k * w))

/-! ## The operations

The operations that are a `BitVec` operation of Lean are `@[simp]`: `simp` rewrites them to
it, where Lean's lemmas about `BitVec` apply, and `simp only` keeps them unless it is given
them. The dynamic reads and writes, the loops, `settle`, `pow2`, `clog2` and the implicit
operations are not: a proof unfolds them when it needs to. -/

namespace Op

/-- The `w`-bit constant `v mod 2^w`. -/
@[simp] def const (w v : Nat) : BitVec w := BitVec.ofNat w v

/-- `x` as `v` bits, zero-extended or truncated: SV's assignment and context sizing of an
unsigned operand. -/
@[simp] def resize {w : Nat} (v : Nat) (x : BitVec w) : BitVec v := x.setWidth v

/-- `x` as `v` bits, sign-extended or truncated: the same for a signed operand. -/
@[simp] def sresize {w : Nat} (v : Nat) (x : BitVec w) : BitVec v := x.signExtend v

/-- `~x`. -/
@[simp] def not {w : Nat} (x : BitVec w) : BitVec w := ~~~x

/-- `x & y`, on equal widths. -/
@[simp] def and {w : Nat} (x y : BitVec w) : BitVec w := x &&& y

/-- `x | y`, on equal widths. -/
@[simp] def or {w : Nat} (x y : BitVec w) : BitVec w := x ||| y

/-- `x ^ y`, on equal widths. -/
@[simp] def xor {w : Nat} (x y : BitVec w) : BitVec w := x ^^^ y

/-- `x + y`, modulo `2^w`. -/
@[simp] def add {w : Nat} (x y : BitVec w) : BitVec w := x + y

/-- `x - y`, modulo `2^w`. -/
@[simp] def sub {w : Nat} (x y : BitVec w) : BitVec w := x - y

/-- `x * y`, modulo `2^w`: the same for signed and unsigned operands. -/
@[simp] def mul {w : Nat} (x y : BitVec w) : BitVec w := x * y

/-- `2 ** e` at `w` bits, i.e. `2^e mod 2^w`, for an exponent signed or not. For a negative
exponent it is 0, as in SV for a base greater than 1. -/
def pow2 {iw : Nat} (w : Nat) (signed : Bool) (e : BitVec iw) : BitVec w :=
  match indexPos iw signed e with
  | some k => BitVec.twoPow w k
  | none => 0

/-- `$clog2(x)`: the logarithm of `x` in base 2, rounded up, and 0 for `x = 0`. SV reads the
argument as unsigned, and returns an `integer` (32 bits, signed). -/
def clog2 {w : Nat} (x : BitVec w) : BitVec 32 :=
  BitVec.ofNat 32 (if x.toNat ≤ 1 then 0 else Nat.log2 (x.toNat - 1) + 1)

/-- `x == y`: 1 if the operands are equal (two-state). -/
@[simp] def eq {w : Nat} (x y : BitVec w) : BitVec 1 := BitVec.ofBool (x == y)

/-- `x < y`, unsigned. -/
@[simp] def ult {w : Nat} (x y : BitVec w) : BitVec 1 := BitVec.ofBool (x.ult y)

/-- `x <= y`, unsigned. -/
@[simp] def ule {w : Nat} (x y : BitVec w) : BitVec 1 := BitVec.ofBool (x.ule y)

/-- `x < y`, signed (two's complement). -/
@[simp] def slt {w : Nat} (x y : BitVec w) : BitVec 1 := BitVec.ofBool (x.slt y)

/-- `x <= y`, signed (two's complement). -/
@[simp] def sle {w : Nat} (x y : BitVec w) : BitVec 1 := BitVec.ofBool (x.sle y)

/-- `c ? t : e`, with a 1-bit condition (two-state). -/
@[simp] def mux {w : Nat} (c : BitVec 1) (t e : BitVec w) : BitVec w :=
  if c.getLsbD 0 then t else e

/-- `{hi, lo}`, of `w + v` bits. -/
@[simp] def concat {w v : Nat} (hi : BitVec w) (lo : BitVec v) : BitVec (w + v) := hi ++ lo

/-- The static part-select `x[lo +: len]`, offsets from the least significant bit. Bits beyond
`x` read as 0; sv2lean emits it with a well-formedness obligation (`partSelectOk`) that rules
that out for every legal parameter value. -/
@[simp] def slice {w : Nat} (lo len : Nat) (x : BitVec w) : BitVec len := x.extractLsb' lo len

/-- `{n{x}}`, of `w * n` bits. -/
@[simp] def replicate {w : Nat} (n : Nat) (x : BitVec w) : BitVec (w * n) := x.replicate n

/-- `x[i]` for a dynamic index `i`, signed or not. SV reads `X` out of range; this reads 0,
and sv2lean emits a definedness obligation (`inRange`) for every dynamic read, so that the
value read out of range never matters. -/
def bitRead {w iw : Nat} (signed : Bool) (x : BitVec w) (i : BitVec iw) : BitVec 1 :=
  match indexPos iw signed i with
  | some k => BitVec.ofBool (x.getLsbD k)
  | none => 0

/-- `x[i] = b` for a dynamic index `i`; a write out of range has no effect, as in SV. -/
def bitWrite {w iw : Nat} (signed : Bool) (x : BitVec w) (i : BitVec iw) (b : BitVec 1) :
    BitVec w :=
  match indexPos iw signed i with
  | some k => setBit x k (b.getLsbD 0)
  | none => x

/-- `x[i]`, an element of `w` bits of the packed array `x`, for a dynamic index `i`, signed or
not. Out of range it reads 0 where SV reads `X`: as for `bitRead`, sv2lean emits an obligation
(`inRange`) that rules that out. -/
def elemRead {n iw : Nat} (w : Nat) (signed : Bool) (x : BitVec n) (i : BitVec iw) : BitVec w :=
  match indexPos iw signed i with
  | some k => elemAt w x k
  | none => 0

/-- `x[i] = v` for an element of `w` bits of the packed array `x`; a write out of range has no
effect, as in SV. -/
def elemWrite {n w iw : Nat} (signed : Bool) (x : BitVec n) (i : BitVec iw) (v : BitVec w) :
    BitVec n :=
  match indexPos iw signed i with
  | some k => setElem x k v
  | none => x

/-- The loop `for (int k = n - 1; k >= 0; k--) state = body(k, state)`, from `init`. `k` is an
SV `int` (32 bits); `n` is a static `Nat` that sv2lean computes from the loop's bounds
(`forDownCount`), so it never exceeds `2^31` and `k` is exact. -/
def forDown {α : Type} (n : Nat) (init : α) (body : BitVec 32 → α → α) : α :=
  forDownLoop (fun k s => body (BitVec.ofNat 32 k) s) n init

/-- The loop `for (int k = 0; k < n; k++) state = body(k, state)`, from `init`. `k` is 32 bits
wide, signed or not; `n` is a static `Nat` that sv2lean computes from the loop's bound
(`forUpCount`), so it never exceeds `2^32` and `k` is exact. -/
def forUp {α : Type} (n : Nat) (init : α) (body : BitVec 32 → α → α) : α :=
  forUpLoop (fun k s => body (BitVec.ofNat 32 k) s) n init

/-- The value of signals that generated logic drives from each other, bit by bit or element by
element, such as the nodes of a tree, where each node reads its children.

SV gives such signals no order of evaluation, only equations: `x = drive x`, where `drive x`
has every driven bit as its driver computes it from `x`, and every other bit as in `x`. `settle`
evaluates all the drivers at once, `n` times, starting from `init`. sv2lean makes `init` a
choice, i.e. an arbitrary value, so what is proven for every choice holds for every solution of
the equations, whatever `n` is: a solution `x` is what `settle` gives from `init = x`
(`SVCore.settle_of_solution`). `n` is the number of bits or elements of the signals, which is
enough for a design without combinational loops to reach its solution. That it has none, and
that no bit has two drivers, are obligations. -/
def settle {α : Type} (n : Nat) (init : α) (drive : α → α) : α := iterate drive n init

/-! ### Implicit operations

SV applies these without an operator in the source: they give the width of a declared range,
the bit a select starts at, and the iterations of a loop. slang reads the bounds of a range as
signed 32-bit values; sv2lean accepts only 32-bit bound expressions. -/

/-- The number of bits of the range `[msb:lsb]`. -/
def rangeWidth (msb lsb : BitVec 32) : Nat := (msb.toInt - lsb.toInt).natAbs + 1

/-- The offset from the least significant bit of the part-select `[_:lsb]` of a vector
declared `[_:dlsb]`. -/
def sliceLo (dlsb lsb : BitVec 32) : Nat := (lsb.toInt - dlsb.toInt).toNat

/-- The iterations of `for (int k = start; k >= 0; k--)`. -/
def forDownCount (start : BitVec 32) : Nat := (start.toInt + 1).toNat

/-- The iterations of `for (int k = 0; k < stop; k++)`, whose comparison is signed or not. -/
def forUpCount (signed : Bool) (stop : BitVec 32) : Nat :=
  if signed then stop.toInt.toNat else stop.toNat

end Op

/-! ## Obligations

The conditions under which the operations mean what SV means: sv2lean emits them as the
well-formedness and definedness obligations of a module, which make up its `wf`. -/

/-- The range `[msb:lsb]` is descending (`msb ≥ lsb`): bit `i` is at position `i - lsb`.
sv2lean translates selects of descending ranges only, and emits this as an obligation. -/
def rangeDesc (msb lsb : BitVec 32) : Prop := lsb.toInt ≤ msb.toInt

instance (msb lsb : BitVec 32) : Decidable (rangeDesc msb lsb) := by
  unfold rangeDesc; infer_instance

/-- The part-select `[msb:lsb]` of a vector declared `[dmsb:dlsb]` is well formed: both
ranges descend, and the select lies within the declaration. -/
def partSelectOk (dmsb dlsb msb lsb : BitVec 32) : Prop :=
  rangeDesc dmsb dlsb ∧ rangeDesc msb lsb ∧ dlsb.toInt ≤ lsb.toInt ∧ msb.toInt ≤ dmsb.toInt

instance (dmsb dlsb msb lsb : BitVec 32) : Decidable (partSelectOk dmsb dlsb msb lsb) := by
  unfold partSelectOk; infer_instance

/-- The dynamic index `i` selects a bit of a `w`-bit vector, or an element of an array of `w`
elements: what `bitRead` and `elemRead` need to read what SV reads. -/
def inRange (w iw : Nat) (signed : Bool) (i : BitVec iw) : Prop :=
  match indexPos iw signed i with
  | some k => k < w
  | none => False

instance (w iw : Nat) (signed : Bool) (i : BitVec iw) : Decidable (inRange w iw signed i) := by
  unfold inRange; split <;> infer_instance

/-- The position that the index `i` selects, which `inRange` says exists. The obligations that
generated logic has one driver per bit or element, and no combinational loop, name bits and
elements by it. -/
def position {iw : Nat} (signed : Bool) (i : BitVec iw) : Nat := (indexPos iw signed i).getD 0

end SVCore
