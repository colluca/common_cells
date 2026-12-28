/-
Copyright 2026 ETH Zurich and University of Bologna.
Solderpad Hardware License, Version 0.51, see LICENSE for details.
SPDX-License-Identifier: SHL-0.51
-/
import Propositions
import SVCore.Lemmas

/-!
# `cc_lzc`: its obligations, for every legal `Width` and both values of `Mode`

Proofs of the propositions that `pulp-formal prepare cc_lzc --backend sv2lean` generates, from
the RTL, the canonical spec and the harnesses of pulp-formal. `Width` ranges over its declared
type, `int unsigned` (`BitVec 32`), restricted only by the spec's parameter-only assumption
`legal_width: Width > 0 && Width <= 32'h7FFF_FFFF`, and `Mode` over both its values.

The argument has three parts, which meet in the predicate `First`: `x` is the position of the
first one of the input, in counting order.

1. The RTL is a binary tree over the input. Node `k` of level `l` covers a block of
   `2^(NumLevels-l)` input bits. By induction from the leaves to the root, `sel_nodes` says
   whether the block holds a one, and `index_nodes` where the first one is.
2. The spec is a loop over the input. By induction on its iterations, `found` says whether the
   bits seen so far hold a one, and `cnt_o` where the first one is.
3. The first one is unique, so the RTL and the spec agree.
-/

open SVCore

namespace Proofs

/-! ## The first one of a block of bits -/

/-- `s` says whether the bits `t` hold a one at a position in `[lo, hi)`. If so, `x` is the first
such position, and otherwise `x` is `last`. -/
def First (t : Nat → Bool) (lo hi last : Nat) (s : Bool) (x : Nat) : Prop :=
  (s = true ∧ lo ≤ x ∧ x < hi ∧ t x = true ∧ ∀ j, lo ≤ j → j < x → t j = false) ∨
  (s = false ∧ x = last ∧ ∀ j, lo ≤ j → j < hi → t j = false)

/-- There is one first position at most. -/
theorem First.unique {t : Nat → Bool} {lo hi last : Nat} {s s' : Bool} {x x' : Nat}
    (h : First t lo hi last s x) (h' : First t lo hi last s' x') : s = s' ∧ x = x' := by
  rcases h with ⟨rfl, h1, h2, h3, h4⟩ | ⟨rfl, h1, h2⟩ <;>
    rcases h' with ⟨rfl, g1, g2, g3, g4⟩ | ⟨rfl, g1, g2⟩
  · refine ⟨rfl, ?_⟩
    rcases Nat.lt_trichotomy x x' with h | h | h
    · rw [g4 x h1 h] at h3; cases h3
    · exact h
    · rw [h4 x' g1 h] at g3; cases g3
  · rw [g2 x h1 h2] at h3; cases h3
  · rw [h2 x' g1 g2] at g3; cases g3
  · exact ⟨rfl, h1.trans g1.symm⟩

/-- What a node of the tree computes from its two children: the first one of a block is that of
its lower half if there is one, and that of its upper half otherwise. -/
theorem First.merge {t : Nat → Bool} {lo mid hi last last' : Nat} {s s' : Bool} {x x' : Nat}
    (h : First t lo mid last s x) (h' : First t mid hi last' s' x') (h1 : lo ≤ mid)
    (h2 : mid ≤ hi) : First t lo hi last' (s || s') (if s then x else x') := by
  rcases h with ⟨rfl, a1, a2, a3, a4⟩ | ⟨rfl, a1, a2⟩
  · exact .inl ⟨rfl, a1, by simpa using (by omega : x < hi), by simpa using a3,
      by simpa using a4⟩
  · have below : ∀ j, lo ≤ j → j < mid → t j = false := a2
    rcases h' with ⟨rfl, b1, b2, b3, b4⟩ | ⟨rfl, b1, b2⟩
    · refine .inl ⟨rfl, by simp; omega, by simpa using b2, by simpa using b3, fun j j1 j2 => ?_⟩
      simp only [Bool.false_eq_true, ite_false] at j2
      by_cases hj : j < mid
      · exact below j j1 hj
      · exact b4 j (by omega) j2
    · refine .inr ⟨rfl, by simpa using b1, fun j j1 j2 => ?_⟩
      by_cases hj : j < mid
      · exact below j j1 hj
      · exact b2 j (by omega) j2

/-- A block of one bit. -/
theorem First.single (t : Nat → Bool) (a last : Nat) :
    First t a (a + 1) last (t a) (if t a then a else last) := by
  cases h : t a
  · refine .inr ⟨rfl, by simp, fun j h1 h2 => ?_⟩
    rw [show j = a by omega, h]
  · exact .inl ⟨rfl, by simp, by simp, by simpa using h, fun j h1 h2 => by simp at h2; omega⟩

/-- Bits that are 0 from position `w` on do not change the first one. -/
theorem First.clip {t t' : Nat → Bool} {w hi last : Nat} {s : Bool} {x : Nat}
    (h : First t 0 hi last s x) (hw : w ≤ hi) (h0 : ∀ j, w ≤ j → t j = false)
    (he : ∀ j, j < w → t j = t' j) : First t' 0 w last s x := by
  rcases h with ⟨rfl, h1, h2, h3, h4⟩ | ⟨rfl, h1, h2⟩
  · have hx : x < w := by
      rcases Nat.lt_or_ge x w with h | h
      · exact h
      · rw [h0 x h] at h3; cases h3
    exact .inl ⟨rfl, h1, hx, by rw [← he x hx]; exact h3,
      fun j j1 j2 => by rw [← he j (by omega)]; exact h4 j j1 j2⟩
  · exact .inr ⟨rfl, h1, fun j j1 j2 => by rw [← he j j2]; exact h2 j j1 (by omega)⟩

/-- The bits in counting order: from the most significant one if `Mode` is
`LZC_LEADING_ZERO_CNT`, and from the least significant one otherwise. -/
def scan (mode : BitVec 1) {w : Nat} (a : BitVec w) (j : Nat) : Bool :=
  decide (j < w) && if mode = 1#1 then a.getLsbD (w - 1 - j) else a.getLsbD j

/-- What both the RTL and the spec compute, from the bits `t` in counting order: `empty_o` says
whether there is no one, and `cnt_o` is the position of the first one, or `Width - 1` if there
is none (1 for `Width = 1`). -/
def Correct (w : Nat) (t : Nat → Bool) (empty : BitVec 1) (cnt : Nat) : Prop :=
  First t 0 w (if w = 1 then 1 else w - 1) (!empty.getLsbD 0) cnt

/-! ## Loops and conditions -/

theorem mux_ofBool {w : Nat} (b : Bool) (x y : BitVec w) :
    Op.mux (BitVec.ofBool b) x y = if b then x else y := by cases b <;> rfl

theorem forUpLoop_congr {α : Type} (f g : Nat → α → α) (n : Nat) (s : α)
    (h : ∀ m, m < n → ∀ x, f m x = g m x) : forUpLoop f n s = forUpLoop g n s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forUpLoop, forUpLoop, ih fun m hm => h m (by omega), h n (by omega)]

/-- The position of node `k` of level `l` in `sel_nodes` and `index_nodes`. -/
def node (l k : Nat) : Nat := 2 ^ l - 1 + k

theorem node_lt {n l k : Nat} (hl : l < n) (hk : k < 2 ^ l) : node l k + 1 < 2 ^ n := by
  have h1 := Nat.pow_le_pow_right (n := 2) (by omega) (show l + 1 ≤ n from hl)
  have h2 := Nat.two_pow_pos l
  rw [Nat.pow_succ] at h1
  unfold node; omega

theorem node_inj {l l' k k' : Nat} (hk : k < 2 ^ l) (hk' : k' < 2 ^ l')
    (h : node l k = node l' k') : l = l' ∧ k = k' := by
  rcases Nat.lt_trichotomy l l' with hl | hl | hl
  · have := node_lt hl hk; unfold node at *; omega
  · subst hl; unfold node at h; exact ⟨rfl, by omega⟩
  · have := node_lt hl hk'; unfold node at *; omega

/-- The value of a node after the loops over the levels and over the nodes of a level, each of
which writes one node: what its iteration wrote. `get s i` reads node `i`. -/
theorem tree_loops {α β : Type} (get : α → Nat → β) (body : Nat → Nat → α → α)
    (v : Nat → Nat → β) (n : Nat)
    (h : ∀ l k, l < n → k < 2 ^ l → ∀ s i, i < 2 ^ n →
      get (body l k s) i = if i = node l k then v l k else get s i)
    (x : α) (l k : Nat) (hl : l < n) (hk : k < 2 ^ l) :
    get (forUpLoop (fun l s => forUpLoop (body l) (2 ^ l) s) n x) (node l k) = v l k := by
  have hi : node l k < 2 ^ n := by have := node_lt hl hk; omega
  apply forUpLoop_write _ (get · (node l k)) n l _ _ hl
  · intro s
    apply forUpLoop_write _ (get · (node l k)) _ k _ _ hk
    · intro s; rw [h l k hl hk s _ hi]; simp
    · intro m h1 h2 s
      rw [h l m hl h2 s _ hi, ite_eq_right]
      intro e; have := (node_inj hk h2 e).2; omega
  · intro m h1 h2 s
    apply forUpLoop_keep _ (get · (node l k))
    intro m' h3 s
    rw [h m m' h2 h3 s _ hi, ite_eq_right]
    intro e; have := (node_inj hk h3 e).1; omega

/-- The index expression of a node, `2 ** l - 1 + k`. -/
theorem node_index (l k : Nat) :
    BitVec.ofNat 32 (2 ^ l) - 1#32 + BitVec.ofNat 32 k = BitVec.ofNat 32 (node l k) := by
  rw [ofNat_sub_one_32 _ (Nat.two_pow_pos l), ← BitVec.ofNat_add]; rfl

/-! ## The RTL, for `Width > 1` -/

section Dut
open Gen.cc_lzc

/-- The facts about the parameters that the proof uses, with `n` for `NumLevels`. -/
structure Sizes (r : Params) (n : Nat) : Prop where
  width : 1 < r.Width.toNat
  levels : (NumLevels r).toNat = n
  pos : 0 < n
  small : n ≤ 31
  fits : r.Width.toNat ≤ 2 ^ n
  tight : 2 ^ (n - 1) < r.Width.toNat
  in_i : W_in_i r = r.Width.toNat
  sel_nodes : W_sel_nodes r = 2 ^ n
  elem : W_index_lut_elem r = n
  index_lut : W_index_lut r = r.Width.toNat * n
  index_nodes : W_index_nodes r = 2 ^ n * n
  cnt_o : W_cnt_o r = n
  repl : (v r).toInt.toNat = n
  count_i : count_i r = r.Width.toNat
  count_j : count_j r = r.Width.toNat
  count_level : count_level r = n

theorem pow2_unsigned (e : BitVec 32) : Op.pow2 32 false e = BitVec.ofNat 32 (2 ^ e.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [Op.pow2, indexPos, BitVec.toNat_twoPow]

theorem idx_width_eq (w : BitVec 32) (h : 1 < w.toNat) :
    Gen.cc_pkg.idx_width w = Op.clog2 w := by
  have : Op.ult (Op.const 32 1) w = 1#1 := by simp [BitVec.ult, h]
  rw [Gen.cc_pkg.idx_width, this]; rfl

theorem sizes (r : Params) (h0 : 1 < r.Width.toNat) (h1 : r.Width.toNat < 2 ^ 31) :
    Sizes r (NumLevels r).toNat := by
  obtain ⟨c1, c2, c3, c4⟩ := clog2_spec h0
  have hn : NumLevels r = Op.clog2 r.Width := rfl
  rw [← hn] at c1 c2 c3 c4
  have small : (NumLevels r).toNat ≤ 31 := by
    rcases Nat.lt_or_ge 31 (NumLevels r).toNat with h | h
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (show 31 ≤ (NumLevels r).toNat - 1 by omega)
      omega
    · exact h
  have p31 := Nat.pow_le_pow_right (n := 2) (by omega) small
  have lv : (NumLevels r).toNat < 2 ^ 31 := by omega
  have e1 : W_in_i r = r.Width.toNat := by
    unfold W_in_i msb_in_i; exact rangeWidth_sub_one (by omega) h1
  have e2 : W_sel_nodes r = 2 ^ (NumLevels r).toNat := by
    unfold W_sel_nodes msb_sel_nodes; rw [pow2_unsigned]
    exact rangeWidth_ofNat_sub_one _ (Nat.two_pow_pos _) p31
  have e3 : W_index_lut_elem r = (NumLevels r).toNat := by
    unfold W_index_lut_elem msb_index_lut_elem; exact rangeWidth_sub_one c1 lv
  refine ⟨h0, rfl, c1, small, c3, c4, e1, e2, e3, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · unfold W_index_lut; rw [e1, e3]
  · unfold W_index_nodes; rw [e2, e3]
  · unfold W_cnt_o msb_cnt_o CntWidth; rw [idx_width_eq _ h0]
    exact rangeWidth_sub_one c1 lv
  · have : v r = NumLevels r := rfl
    rw [this, toInt_of_lt lv]; rfl

variable {r : Params} {n : Nat} (z : Sizes r n)
include z

/-! ### The conditions of the generate blocks, and the loop counts -/

theorem levels_lt (l : Nat) (hl : l < n) : 2 ^ l < 2 ^ 31 := by
  have := z.small
  have := Nat.pow_lt_pow_right (a := 2) (by omega) (show l < 31 by omega)
  exact this

theorem count_k_eq (l : Nat) (hl : l < n) : count_k r (BitVec.ofNat 32 l) = 2 ^ l := by
  have := z.small
  have := levels_lt z l hl
  unfold count_k Op.forUpCount
  rw [pow2_ofNat_32 l (by omega), toInt_ofNat_32 _ this]
  exact Int.toNat_natCast _

theorem last_level_eq (l : Nat) (hl : l < n) :
    g_last_level r (BitVec.ofNat 32 l) = BitVec.ofBool (decide (l + 1 = n)) := by
  have := z.small; have h1 := z.pos; have h2 := z.levels
  have h3 := toNat_sub_one (w := NumLevels r) (by omega)
  unfold g_last_level Op.eq
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [Op.sub, Op.const, h3, BitVec.toNat_ofNat]; omega

/-- A leaf `k` of the tree covers the input bits `2k` and `2k+1`, and `2k` is no 32-bit
overflow. -/
theorem leaf_lt (l k : Nat) (hl : l < n) (hk : k < 2 ^ l) : 2 * k + 1 < 2 ^ 31 := by
  have := z.small
  have h1 := Nat.pow_le_pow_right (n := 2) (by omega) (show l ≤ 30 by omega)
  omega

omit z in
theorem double_eq (k : Nat) (hk : 2 * k + 1 < 2 ^ 31) :
    (BitVec.ofNat 32 k * 2#32).toNat = 2 * k := by
  rw [BitVec.toNat_mul]; simp; omega

theorem reduce_eq (k : Nat) (hk : 2 * k + 1 < 2 ^ 31) :
    g_reduce r (BitVec.ofNat 32 k) = BitVec.ofBool (decide (2 * k + 1 < r.Width.toNat)) := by
  have h1 := z.width
  have h2 := toNat_sub_one (w := r.Width) (by omega)
  unfold g_reduce
  simp only [Op.ult, BitVec.ult, Op.mul, Op.sub, Op.const, h2, double_eq k hk]
  congr 2; rw [eq_iff_iff]; omega

theorem base_eq (k : Nat) (hk : 2 * k + 1 < 2 ^ 31) :
    g_base r (BitVec.ofNat 32 k) = BitVec.ofBool (decide (2 * k + 1 = r.Width.toNat)) := by
  have h1 := z.width
  have h2 := toNat_sub_one (w := r.Width) (by omega)
  unfold g_base Op.eq
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [Op.mul, Op.sub, Op.const, h2, double_eq k hk]; omega

theorem out_eq (k : Nat) (hk : 2 * k + 1 < 2 ^ 31) :
    g_out_of_range r (BitVec.ofNat 32 k) =
      BitVec.ofBool (decide (r.Width.toNat < 2 * k + 1)) := by
  have h1 := z.width
  have h2 := toNat_sub_one (w := r.Width) (by omega)
  unfold g_out_of_range
  simp only [Op.ult, BitVec.ult, Op.mul, Op.sub, Op.const, h2, double_eq k hk]
  congr 2; rw [eq_iff_iff]; omega

/-! ### The signals of the RTL

Each definition restates the drivers of one signal as the generated program has them, and
`run_eq` below checks that it is the same term. -/

omit z

/-- `in_tmp`, the input in counting order. -/
def inTmp (r : Params) (a c : BitVec (W_in_i r)) : BitVec (W_in_i r) :=
  Op.mux (g_flip r)
    (Op.forUp (count_i r) c fun i s => Op.bitWrite false s i
      (Op.bitRead false a (Op.sub (Op.sub r.Width (Op.const 32 1)) i))) a

/-- `index_lut`, whose element `j` is `j`. -/
def indexLut (r : Params) (c : BitVec (W_index_lut r)) : BitVec (W_index_lut r) :=
  Op.forUp (count_j r) c fun j s => Op.elemWrite true s j
    (Op.resize (W_index_lut_elem r) (Op.resize ((NumLevels r).toNat) j))

/-- The index `2 ** level - 1 + k`, as the RTL writes it. -/
def at_ (l k : BitVec 32) : BitVec 32 :=
  Op.add (Op.sub (Op.pow2 32 true l) (Op.const 32 1)) k

/-- The index `2 ** (level + 1) - 1 + k * 2` of the lower child of a node. -/
def lower (l k : BitVec 32) : BitVec 32 :=
  Op.add (Op.sub (Op.pow2 32 true (Op.add l (Op.const 32 1))) (Op.const 32 1))
    (Op.mul k (Op.const 32 2))

/-- `sel_nodes` as its drivers compute it from its value `x`. -/
def selDrive (r : Params) (t : BitVec (W_in_i r)) (x : BitVec (W_sel_nodes r)) :
    BitVec (W_sel_nodes r) :=
  Op.forUp (count_level r) x fun l s => Op.mux (g_last_level r l)
    (Op.forUp (count_k r l) s fun k s =>
      let s1 := Op.mux (g_reduce r k) (Op.bitWrite true s (at_ l k)
        (Op.or (Op.bitRead true t (Op.mul k (Op.const 32 2)))
          (Op.bitRead true t (Op.add (Op.mul k (Op.const 32 2)) (Op.const 32 1))))) s
      let s2 := Op.mux (g_base r k) (Op.bitWrite true s1 (at_ l k)
        (Op.bitRead true t (Op.mul k (Op.const 32 2)))) s1
      Op.mux (g_out_of_range r k) (Op.bitWrite true s2 (at_ l k) (Op.const 1 0)) s2)
    (Op.forUp (count_l r l) s fun k s => Op.bitWrite true s (at_ l k)
      (Op.or (Op.bitRead true x (lower l k))
        (Op.bitRead true x (Op.add (lower l k) (Op.const 32 1)))))

/-- `index_nodes` as its drivers compute it from its value `x`. -/
def indexDrive (r : Params) (t : BitVec (W_in_i r)) (lut : BitVec (W_index_lut r))
    (sel : BitVec (W_sel_nodes r)) (x : BitVec (W_index_nodes r)) : BitVec (W_index_nodes r) :=
  Op.forUp (count_level r) x fun l s => Op.mux (g_last_level r l)
    (Op.forUp (count_k r l) s fun k s =>
      let s1 := Op.mux (g_reduce r k) (Op.elemWrite true s (at_ l k)
        (Op.mux (Op.eq (Op.bitRead true t (Op.mul k (Op.const 32 2))) (Op.const 1 1))
          (Op.elemRead (W_index_lut_elem r) true lut (Op.mul k (Op.const 32 2)))
          (Op.elemRead (W_index_lut_elem r) true lut
            (Op.add (Op.mul k (Op.const 32 2)) (Op.const 32 1))))) s
      let s2 := Op.mux (g_base r k) (Op.elemWrite true s1 (at_ l k)
        (Op.elemRead (W_index_lut_elem r) true lut (Op.mul k (Op.const 32 2)))) s1
      Op.mux (g_out_of_range r k) (Op.elemWrite true s2 (at_ l k)
        (Op.resize (W_index_lut_elem r) (Op.resize ((NumLevels r).toNat)
          (Op.sub r.Width (Op.const 32 1))))) s2)
    (Op.forUp (count_l r l) s fun k s => Op.elemWrite true s (at_ l k)
      (Op.mux (Op.eq (Op.bitRead true sel (lower l k)) (Op.const 1 1))
        (Op.elemRead (W_index_lut_elem r) true x (lower l k))
        (Op.elemRead (W_index_lut_elem r) true x (Op.add (lower l k) (Op.const 32 1)))))

/-- `sel_nodes`, from any initial value `c`. -/
def selNodes (r : Params) (t : BitVec (W_in_i r)) (c : BitVec (W_sel_nodes r)) :=
  Op.settle (W_sel_nodes r) c (selDrive r t)

/-- `index_nodes`, from any initial value `c`. -/
def indexNodes (r : Params) (t : BitVec (W_in_i r)) (lut : BitVec (W_index_lut r))
    (sel : BitVec (W_sel_nodes r)) (c : BitVec (W_index_nodes r)) :=
  Op.settle (W_sel_nodes r) c (indexDrive r t lut sel)

/-- The generated program, in terms of these signals. -/
theorem run_eq (r : Params) (a : BitVec (W_in_i r)) (c : Choices r) :
    let t := inTmp r a c.in_tmp
    let sel := selNodes r t c.sel_nodes
    let idx := indexNodes r t (indexLut r c.index_lut) sel c.index_nodes
    let w := max (max (W_index_lut_elem r) (1 * (v r).toInt.toNat)) (W_cnt_o r)
    (run r ⟨a⟩ c).out =
      ⟨Op.mux (gen_degenerate_lzc r)
          (Op.bitWrite true c.cnt_o 0#32 (Op.not (Op.slice 0 1 a)))
          (Op.resize (W_cnt_o r) (Op.mux (Op.ult (Op.const 32 0) (NumLevels r))
            (Op.resize w (Op.elemRead (W_index_lut_elem r) true idx (Op.const 32 0)))
            (Op.resize w (Op.replicate (v r).toInt.toNat (Op.const 1 0))))),
        Op.mux (gen_degenerate_lzc r) (Op.not (Op.slice 0 1 a))
          (Op.mux (Op.ult (Op.const 32 0) (NumLevels r)) (Op.not (Op.slice 0 1 sel))
            (Op.not (Op.not (Op.eq a (Op.const (W_in_i r) 0)))))⟩ := rfl

include z

theorem inTmp_bit (a c : BitVec (W_in_i r)) (j : Nat) (hj : j < r.Width.toNat) :
    (inTmp r a c).getLsbD j = scan r.Mode a j := by
  have h1 := z.width; have hw := z.in_i
  have hs := toNat_sub_one (w := r.Width) (by omega)
  unfold inTmp g_flip scan Op.eq
  rw [mux_ofBool]
  by_cases hm : r.Mode = 1#1
  · have : (r.Mode == Gen.cc_pkg.LZC_LEADING_ZERO_CNT) = true := by rw [hm]; rfl
    rw [ite_eq_left this, ite_eq_left hm]
    unfold Op.forUp; rw [z.count_i]
    apply forUpLoop_write _ (BitVec.getLsbD · j) _ j _ _ hj
    · intro x
      dsimp only
      rw [bitWrite_unsigned, bitRead_unsigned, getLsbD_setBit _ _ _ _ (by omega)]
      have e : (Op.sub (Op.sub r.Width (Op.const 32 1)) (BitVec.ofNat 32 j)).toNat =
          W_in_i r - 1 - j := by
        simp only [Op.sub, Op.const, BitVec.toNat_sub (r.Width - 1#32), hs, BitVec.toNat_ofNat]
        omega
      rw [e]; simp [hw, hj]; omega
    · intro m h2 h3 x
      dsimp only
      rw [bitWrite_unsigned, getLsbD_setBit _ _ _ _ (by omega), ite_eq_right]
      simp; omega
  · have : ¬ (r.Mode == Gen.cc_pkg.LZC_LEADING_ZERO_CNT) = true := by
      rw [beq_iff_eq]; exact hm
    rw [ite_eq_right this, ite_eq_right hm]; simp [hw, hj]

theorem indexLut_elem (c : BitVec (W_index_lut r)) (j : Nat) (hj : j < r.Width.toNat)
    (h31 : r.Width.toNat < 2 ^ 31) :
    (elemAt (W_index_lut_elem r) (indexLut r c) j).toNat = j := by
  have hf := z.fits; have he := z.elem; have hl := z.levels
  suffices h : elemAt (W_index_lut_elem r) (indexLut r c) j = BitVec.ofNat _ j by
    rw [h, BitVec.toNat_ofNat, he]; exact Nat.mod_eq_of_lt (by omega)
  unfold indexLut Op.forUp; rw [z.count_j]
  apply forUpLoop_write _ (elemAt (W_index_lut_elem r) · j) _ j _ _ hj
  · intro x
    dsimp only
    rw [elemWrite_ofNat_32 _ _ (by omega), elemAt_setElem_self]
    · apply BitVec.eq_of_toNat_eq
      simp only [Op.resize, BitVec.toNat_setWidth, BitVec.toNat_ofNat, he, hl]
      rw [Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega), Nat.mod_mod]
    · rw [z.index_lut, he, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  · intro m h1 h2 x
    dsimp only
    rw [elemWrite_ofNat_32 _ _ (by omega), elemAt_setElem_ne _ _ _ _ (by omega)]

/-! ### The drivers of a node -/

omit z in
theorem at_eq (l k : Nat) (hl : l < 31) :
    at_ (BitVec.ofNat 32 l) (BitVec.ofNat 32 k) = BitVec.ofNat 32 (node l k) := by
  unfold at_ Op.add Op.sub Op.const
  rw [pow2_ofNat_32 l (by omega), node_index]

omit z in
theorem twice_eq (k : Nat) :
    Op.mul (BitVec.ofNat 32 k) (Op.const 32 2) = BitVec.ofNat 32 (2 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]; omega

omit z in
theorem succ_eq (k : Nat) :
    Op.add (BitVec.ofNat 32 k) (Op.const 32 1) = BitVec.ofNat 32 (k + 1) :=
  (BitVec.ofNat_add ..).symm

omit z in
theorem lower_eq (l k : Nat) (hl : l + 1 < 31) :
    lower (BitVec.ofNat 32 l) (BitVec.ofNat 32 k) = BitVec.ofNat 32 (node (l + 1) (2 * k)) := by
  unfold lower
  rw [twice_eq, succ_eq]
  exact at_eq (l + 1) (2 * k) hl

omit z in
theorem mux_eq_one {w : Nat} (b : Bool) (x y : BitVec w) :
    Op.mux (Op.eq (BitVec.ofBool b) (Op.const 1 1)) x y = if b then x else y := by
  cases b <;> rfl

theorem node_lt_31 (l k : Nat) (hl : l < n) (hk : k < 2 ^ l) : node l k < 2 ^ 31 := by
  have h1 := node_lt hl hk
  have h2 := Nat.pow_le_pow_right (n := 2) (by omega) z.small
  omega

/-- What the drivers compute for node `k` of level `l` of `sel_nodes`. In the last level, a node
reads two bits of the input, and a bit beyond the input is 0. -/
def selNode (n : Nat) (t x : Nat → Bool) (l k : Nat) : Bool :=
  if l + 1 = n then t (2 * k) || t (2 * k + 1)
  else x (node (l + 1) (2 * k)) || x (node (l + 1) (2 * k + 1))

theorem selDrive_node (t : BitVec (W_in_i r)) (x : BitVec (W_sel_nodes r)) (l k : Nat)
    (hl : l < n) (hk : k < 2 ^ l) :
    (selDrive r t x).getLsbD (node l k) = selNode n t.getLsbD x.getLsbD l k := by
  have h31 := z.small
  have loops : selDrive r t x = forUpLoop (fun l s => forUpLoop (fun k s =>
      setBit s (node l k) (selNode n t.getLsbD x.getLsbD l k)) (2 ^ l) s) n x := by
    unfold selDrive Op.forUp
    rw [z.count_level]
    apply forUpLoop_congr
    intro l hl s
    dsimp only
    rw [last_level_eq z l hl, mux_ofBool]
    by_cases hn : l + 1 = n
    · rw [ite_eq_left (by simpa using hn), count_k_eq z l hl]
      apply forUpLoop_congr
      intro k hk s
      have hb := leaf_lt z l k hl hk
      simp only [reduce_eq z k hb, base_eq z k hb, out_eq z k hb, mux_ofBool, twice_eq, succ_eq,
        at_eq l k (by omega), bitRead_ofNat_32 t (2 * k) (by omega),
        bitRead_ofNat_32 t (2 * k + 1) hb,
        bitWrite_ofNat_32 _ (node l k) (node_lt_31 z l k hl hk), selNode, hn, ite_true]
      rcases Nat.lt_trichotomy (2 * k + 1) r.Width.toNat with h | h | h
      · simp [h, show ¬ 2 * k + 1 = r.Width.toNat by omega,
          show ¬ r.Width.toNat < 2 * k + 1 by omega]
      · have := BitVec.getLsbD_of_ge t (2 * k + 1) (by rw [z.in_i]; omega)
        simp [h]
        simp [← h, this]
      · have h1 := BitVec.getLsbD_of_ge t (2 * k + 1) (by rw [z.in_i]; omega)
        have h2 := BitVec.getLsbD_of_ge t (2 * k) (by rw [z.in_i]; omega)
        simp [h, h1, h2, show ¬ 2 * k + 1 = r.Width.toNat by omega,
          show ¬ 2 * k + 1 < r.Width.toNat by omega]
    · rw [ite_eq_right (by simpa using hn), show count_l r = count_k r from rfl,
        count_k_eq z l hl]
      apply forUpLoop_congr
      intro k hk s
      have h1 : 2 * k + 1 < 2 ^ (l + 1) := by rw [Nat.pow_succ]; omega
      have e : ∀ m, node l m + 1 = node l (m + 1) := fun m => rfl
      simp only [at_eq l k (by omega), lower_eq l k (by omega), succ_eq,
        show node (l + 1) (2 * k) + 1 = node (l + 1) (2 * k + 1) from rfl,
        bitRead_ofNat_32 x _ (node_lt_31 z (l + 1) (2 * k) (by omega) (by omega)),
        bitRead_ofNat_32 x _ (node_lt_31 z (l + 1) (2 * k + 1) (by omega) h1),
        bitWrite_ofNat_32 _ (node l k) (node_lt_31 z l k hl hk), selNode, hn, ite_false]
      simp
  rw [loops]
  refine tree_loops (fun s i => BitVec.getLsbD s i) _ _ n ?_ x l k hl hk
  intro l k _ _ s i hi
  exact getLsbD_setBit _ _ _ _ (by rw [z.sel_nodes]; exact hi)

/-- What the drivers compute for node `k` of level `l` of `index_nodes`. -/
def indexNode (n w : Nat) (t sel : Nat → Bool) (lut x : Nat → BitVec m) (last : BitVec m)
    (l k : Nat) : BitVec m :=
  if l + 1 = n then
    if 2 * k + 1 < w then if t (2 * k) then lut (2 * k) else lut (2 * k + 1)
    else if 2 * k + 1 = w then lut (2 * k) else last
  else if sel (node (l + 1) (2 * k)) then x (node (l + 1) (2 * k))
    else x (node (l + 1) (2 * k + 1))

theorem indexDrive_node (t : BitVec (W_in_i r)) (lut : BitVec (W_index_lut r))
    (sel : BitVec (W_sel_nodes r)) (x : BitVec (W_index_nodes r)) (l k : Nat)
    (hl : l < n) (hk : k < 2 ^ l) :
    elemAt (W_index_lut_elem r) (indexDrive r t lut sel x) (node l k) =
      indexNode n r.Width.toNat t.getLsbD sel.getLsbD (elemAt _ lut) (elemAt _ x)
        (Op.resize _ (Op.resize ((NumLevels r).toNat) (Op.sub r.Width (Op.const 32 1)))) l k := by
  have h31 := z.small
  have loops : indexDrive r t lut sel x = forUpLoop (fun l s => forUpLoop (fun k s =>
      setElem s (node l k) (indexNode n r.Width.toNat t.getLsbD sel.getLsbD
        (elemAt (W_index_lut_elem r) lut) (elemAt _ x)
        (Op.resize _ (Op.resize ((NumLevels r).toNat) (Op.sub r.Width (Op.const 32 1)))) l k))
      (2 ^ l) s) n x := by
    unfold indexDrive Op.forUp
    rw [z.count_level]
    apply forUpLoop_congr
    intro l hl s
    dsimp only
    rw [last_level_eq z l hl, mux_ofBool]
    by_cases hn : l + 1 = n
    · rw [ite_eq_left (by simpa using hn), count_k_eq z l hl]
      apply forUpLoop_congr
      intro k hk s
      have hb := leaf_lt z l k hl hk
      simp only [reduce_eq z k hb, base_eq z k hb, out_eq z k hb, mux_ofBool, twice_eq, succ_eq,
        at_eq l k (by omega), bitRead_ofNat_32 t (2 * k) (by omega), mux_eq_one,
        elemRead_ofNat_32 _ lut (2 * k) (by omega), elemRead_ofNat_32 _ lut (2 * k + 1) hb,
        elemWrite_ofNat_32 _ (node l k) (node_lt_31 z l k hl hk), indexNode, hn, ite_true]
      rcases Nat.lt_trichotomy (2 * k + 1) r.Width.toNat with h | h | h
      · simp only [h, show ¬ 2 * k + 1 = r.Width.toNat by omega,
          show ¬ r.Width.toNat < 2 * k + 1 by omega, decide_true, decide_false, ite_true,
          Bool.false_eq_true, ite_false]
      · simp only [h, Nat.lt_irrefl, decide_true, decide_false, ite_true, Bool.false_eq_true,
          ite_false]
      · simp only [h, show ¬ 2 * k + 1 = r.Width.toNat by omega,
          show ¬ 2 * k + 1 < r.Width.toNat by omega, decide_true, decide_false, ite_true,
          Bool.false_eq_true, ite_false]
    · rw [ite_eq_right (by simpa using hn), show count_l r = count_k r from rfl,
        count_k_eq z l hl]
      apply forUpLoop_congr
      intro k hk s
      have h1 : 2 * k + 1 < 2 ^ (l + 1) := by rw [Nat.pow_succ]; omega
      simp only [at_eq l k (by omega), lower_eq l k (by omega), succ_eq, mux_eq_one,
        show node (l + 1) (2 * k) + 1 = node (l + 1) (2 * k + 1) from rfl,
        bitRead_ofNat_32 sel _ (node_lt_31 z (l + 1) (2 * k) (by omega) (by omega)),
        elemRead_ofNat_32 _ x _ (node_lt_31 z (l + 1) (2 * k) (by omega) (by omega)),
        elemRead_ofNat_32 _ x _ (node_lt_31 z (l + 1) (2 * k + 1) (by omega) h1),
        elemWrite_ofNat_32 _ (node l k) (node_lt_31 z l k hl hk), indexNode, hn, ite_false]
  rw [loops]
  refine tree_loops (fun s i => elemAt (W_index_lut_elem r) s i) _ _ n ?_ x l k hl hk
  intro l k h1 h2 s i hi
  split
  · next h =>
    subst h
    apply elemAt_setElem_self
    rw [z.index_nodes, z.elem, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  · next h => exact elemAt_setElem_ne _ _ _ _ h

/-! ### The tree, by induction from its leaves to its root -/

omit z

/-- What `sel_nodes` and `index_nodes` hold for node `k` of level `l` of a tree of `n` levels:
the first one of the block of `2^(n-l)` bits that the node covers, or the last bit of the block
that exists if there is none. -/
def Node (t : Nat → Bool) (w n l k : Nat) (s : Bool) (x : Nat) : Prop :=
  First t (k * 2 ^ (n - l)) ((k + 1) * 2 ^ (n - l)) (min ((k + 1) * 2 ^ (n - l)) w - 1) s x

theorem Node.leaf {t : Nat → Bool} {w n l k : Nat} (h0 : ∀ j, w ≤ j → t j = false)
    (hn : l + 1 = n) : Node t w n l k (t (2 * k) || t (2 * k + 1))
      (if 2 * k + 1 < w then if t (2 * k) then 2 * k else 2 * k + 1
        else if 2 * k + 1 = w then 2 * k else w - 1) := by
  have h := (First.single t (2 * k) 0).merge
    (First.single t (2 * k + 1) (min (2 * k + 1 + 1) w - 1)) (by omega) (by omega)
  have e1 : k * 2 ^ (n - l) = 2 * k := by rw [show n - l = 1 by omega]; omega
  have e2 : (k + 1) * 2 ^ (n - l) = 2 * k + 1 + 1 := by rw [show n - l = 1 by omega]; omega
  unfold Node
  rw [e1, e2]
  have e : (if t (2 * k) = true then if t (2 * k) = true then 2 * k else 0
      else if t (2 * k + 1) = true then 2 * k + 1 else min (2 * k + 1 + 1) w - 1) =
      (if 2 * k + 1 < w then if t (2 * k) then 2 * k else 2 * k + 1
        else if 2 * k + 1 = w then 2 * k else w - 1) := by
    by_cases h1 : 2 * k + 1 < w
    · cases t (2 * k) <;> cases t (2 * k + 1) <;> simp [h1] <;> omega
    · rw [h0 (2 * k + 1) (by omega)]
      by_cases h2 : 2 * k + 1 = w
      · cases t (2 * k) <;> simp [h2] <;> omega
      · rw [h0 (2 * k) (by omega)]; simp [h1, h2]; omega
  rw [← e]; exact h

theorem Node.inner {t : Nat → Bool} {w n l k : Nat} {s s' : Bool} {x x' : Nat}
    (hl : l + 1 < n) (h : Node t w n (l + 1) (2 * k) s x)
    (h' : Node t w n (l + 1) (2 * k + 1) s' x') :
    Node t w n l k (s || s') (if s then x else x') := by
  have e : 2 ^ (n - l) = 2 * 2 ^ (n - (l + 1)) := by
    rw [show n - l = n - (l + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have e1 : k * 2 ^ (n - l) = 2 * k * 2 ^ (n - (l + 1)) := by
    rw [e]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have e2 : (k + 1) * 2 ^ (n - l) = (2 * k + 1 + 1) * 2 ^ (n - (l + 1)) := by
    rw [e, ← Nat.mul_assoc]; congr 1; omega
  unfold Node at *
  rw [e1, e2]
  exact h.merge h' (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))

include z

theorem beyond (t : BitVec (W_in_i r)) (j : Nat) (hj : r.Width.toNat ≤ j) :
    t.getLsbD j = false := BitVec.getLsbD_of_ge t j (by rw [z.in_i]; exact hj)

/-- After `m` steps of `settle`, the last `m` levels are right, whatever the initial value. The
steps are more than the levels, so all are. -/
theorem selNodes_ok (t : BitVec (W_in_i r)) (c : BitVec (W_sel_nodes r)) (l k : Nat)
    (hl : l < n) (hk : k < 2 ^ l) :
    ∃ x, Node t.getLsbD r.Width.toNat n l k ((selNodes r t c).getLsbD (node l k)) x := by
  have inv := settle_inv (W_sel_nodes r) (selDrive r t) c
    (fun m y => ∀ l k, l < n → n ≤ l + m → k < 2 ^ l →
      ∃ x, Node t.getLsbD r.Width.toNat n l k (y.getLsbD (node l k)) x)
    (fun l k h1 h2 _ => by omega)
    (fun m y ih l k h1 h2 h3 => by
      rw [selDrive_node z t y l k h1 h3, selNode]
      split
      · next hn => exact ⟨_, Node.leaf (beyond z t) hn⟩
      · next hn =>
        have h4 : 2 * k + 1 < 2 ^ (l + 1) := by rw [Nat.pow_succ]; omega
        obtain ⟨x, hx⟩ := ih (l + 1) (2 * k) (by omega) (by omega) (by omega)
        obtain ⟨x', hx'⟩ := ih (l + 1) (2 * k + 1) (by omega) (by omega) h4
        exact ⟨_, hx.inner (by omega) hx'⟩)
  refine inv l k hl ?_ hk
  have := Nat.lt_two_pow_self (n := n)
  rw [z.sel_nodes]; omega

theorem indexNodes_ok (h31 : r.Width.toNat < 2 ^ 31) (t : BitVec (W_in_i r))
    (c0 : BitVec (W_index_lut r)) (sel : BitVec (W_sel_nodes r)) (c : BitVec (W_index_nodes r))
    (hs : ∀ l k, l < n → k < 2 ^ l →
      ∃ x, Node t.getLsbD r.Width.toNat n l k (sel.getLsbD (node l k)) x)
    (l k : Nat) (hl : l < n) (hk : k < 2 ^ l) :
    Node t.getLsbD r.Width.toNat n l k (sel.getLsbD (node l k))
      (elemAt (W_index_lut_elem r) (indexNodes r t (indexLut r c0) sel c) (node l k)).toNat := by
  have inv := settle_inv (W_sel_nodes r) (indexDrive r t (indexLut r c0) sel) c
    (fun m y => ∀ l k, l < n → n ≤ l + m → k < 2 ^ l →
      Node t.getLsbD r.Width.toNat n l k (sel.getLsbD (node l k))
        (elemAt (W_index_lut_elem r) y (node l k)).toNat)
    (fun l k h1 h2 _ => by omega)
    (fun m y ih l k h1 h2 h3 => by
      obtain ⟨x0, hx0⟩ := hs l k h1 h3
      rw [indexDrive_node z t _ sel y l k h1 h3, indexNode]
      split
      · next hn =>
        have leaf := Node.leaf (k := k) (beyond z t) hn
        rw [(First.unique hx0 leaf).1]
        have last : (Op.resize (W_index_lut_elem r) (Op.resize ((NumLevels r).toNat)
            (Op.sub r.Width (Op.const 32 1)))).toNat = r.Width.toNat - 1 := by
          have h1 := z.width; have h2 := z.fits
          simp only [Op.resize, Op.sub, Op.const, BitVec.toNat_setWidth, z.elem, z.levels,
            toNat_sub_one (w := r.Width) (by omega), Nat.mod_mod]
          exact Nat.mod_eq_of_lt (by omega)
        rw [apply_ite BitVec.toNat, apply_ite BitVec.toNat, apply_ite BitVec.toNat, last]
        split
        · next h => rw [indexLut_elem z c0 _ (by omega) h31, indexLut_elem z c0 _ h h31]
                    simpa [h] using leaf
        · next h =>
          split
          · next h' => rw [indexLut_elem z c0 _ (by omega) h31]; simpa [h, h'] using leaf
          · next h' => simpa [h, h'] using leaf
      · next hn =>
        have h4 : 2 * k + 1 < 2 ^ (l + 1) := by rw [Nat.pow_succ]; omega
        have both := (ih (l + 1) (2 * k) (by omega) (by omega) (by omega)).inner (by omega)
          (ih (l + 1) (2 * k + 1) (by omega) (by omega) h4)
        rw [(First.unique hx0 both).1, apply_ite BitVec.toNat]
        exact both)
  refine inv l k hl ?_ hk
  have := Nat.lt_two_pow_self (n := n)
  rw [z.sel_nodes]; omega

/-! ### The outputs -/

/-- The RTL is correct for `Width > 1`: its outputs are the root of the tree. -/
theorem dut_correct_tree (h31 : r.Width.toNat < 2 ^ 31) (a : BitVec (W_in_i r)) (c : Choices r) :
    Correct r.Width.toNat (scan r.Mode a) (run r ⟨a⟩ c).out.empty_o
      (run r ⟨a⟩ c).out.cnt_o.toNat := by
  have h1 := z.width; have h2 := z.fits; have hp := z.pos
  have deg : gen_degenerate_lzc r = 0#1 := by
    have : ¬ r.Width.toNat ≤ 1 := by omega
    simp [gen_degenerate_lzc, BitVec.ule, this]
  have lev : Op.ult (Op.const 32 0) (NumLevels r) = 1#1 := by
    have : 0 < (NumLevels r).toNat := by rw [z.levels]; exact hp
    simp [BitVec.ult, this]
  have e := run_eq r a c
  dsimp only at e
  rw [e, deg, lev]
  let t := inTmp r a c.in_tmp
  let sel := selNodes r t c.sel_nodes
  let idx := indexNodes r t (indexLut r c.index_lut) sel c.index_nodes
  have root := indexNodes_ok z h31 t c.index_lut sel c.index_nodes
    (fun l k => selNodes_ok z t c.sel_nodes l k) 0 0 hp (by simp)
  have small : (elemAt (W_index_lut_elem r) idx 0).toNat < 2 ^ n :=
    Nat.lt_of_lt_of_eq (elemAt (W_index_lut_elem r) idx 0).isLt (by rw [z.elem])
  have cnt : (Op.resize (W_cnt_o r) (Op.resize (max (max (W_index_lut_elem r)
      (1 * (v r).toInt.toNat)) (W_cnt_o r)) (Op.elemRead (W_index_lut_elem r) true idx
        (Op.const 32 0)))).toNat = (elemAt (W_index_lut_elem r) idx 0).toNat := by
    have : Op.elemRead (W_index_lut_elem r) true idx (Op.const 32 0) =
        elemAt (W_index_lut_elem r) idx 0 := elemRead_ofNat_32 _ idx 0 (by omega)
    rw [this]
    simp only [Op.resize, BitVec.toNat_setWidth, z.elem, z.repl, z.cnt_o, Nat.one_mul,
      Nat.max_self, Nat.mod_mod]
    exact Nat.mod_eq_of_lt small
  have emp : (!(Op.not (Op.slice 0 1 sel)).getLsbD 0) = sel.getLsbD 0 := by simp
  unfold Correct
  show First _ 0 _ _ (!(Op.not (Op.slice 0 1 sel)).getLsbD 0) (Op.resize (W_cnt_o r) (Op.resize _
    (Op.elemRead (W_index_lut_elem r) true idx (Op.const 32 0)))).toNat
  rw [cnt, emp, ite_eq_right (by omega)]
  have last : min (2 ^ n) r.Width.toNat - 1 = r.Width.toNat - 1 := by omega
  refine First.clip (t := t.getLsbD) (hi := 2 ^ n) ?_ h2 (beyond z t)
    (fun j hj => inTmp_bit z a c.in_tmp j hj)
  have root' : First t.getLsbD (0 * 2 ^ (n - 0)) ((0 + 1) * 2 ^ (n - 0))
    (min ((0 + 1) * 2 ^ (n - 0)) r.Width.toNat - 1) (sel.getLsbD 0)
    (elemAt (W_index_lut_elem r) idx 0).toNat := root
  simpa only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.sub_zero, last] using root'

omit z

/-- The RTL is correct for `Width = 1`, where it has no tree. -/
theorem dut_correct_one (hw : r.Width = 1#32) (a : BitVec (W_in_i r)) (c : Choices r) :
    Correct r.Width.toNat (scan r.Mode a) (run r ⟨a⟩ c).out.empty_o
      (run r ⟨a⟩ c).out.cnt_o.toNat := by
  have hi : W_in_i r = 1 := by
    unfold W_in_i msb_in_i; rw [hw]; rfl
  have ho : W_cnt_o r = 1 := by
    unfold W_cnt_o msb_cnt_o CntWidth; rw [hw]; rfl
  have deg : gen_degenerate_lzc r = 1#1 := by unfold gen_degenerate_lzc; rw [hw]; rfl
  have e := run_eq r a c
  dsimp only at e
  rw [e, deg]
  have cnt : (Op.bitWrite true c.cnt_o 0#32 (Op.not (Op.slice 0 1 a))).toNat =
      if a.getLsbD 0 then 0 else 1 := by
    have h : Op.bitWrite true c.cnt_o 0#32 (Op.not (Op.slice 0 1 a)) =
        BitVec.ofNat (W_cnt_o r) (if a.getLsbD 0 then 0 else 1) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi'
      have : i = 0 := by omega
      subst this
      rw [show (0#32) = BitVec.ofNat 32 0 from rfl, bitWrite_ofNat_32 _ 0 (by omega),
        getLsbD_setBit _ _ _ _ hi']
      cases h : a.getLsbD 0 <;> simp [h, ho]
    rw [h, BitVec.toNat_ofNat, ho]; split <;> rfl
  have w1 : r.Width.toNat = 1 := by rw [hw]; rfl
  have s0 : scan r.Mode a 0 = a.getLsbD 0 := by simp [scan, hi]
  unfold Correct
  show First _ 0 _ _ (!(Op.not (Op.slice 0 1 a)).getLsbD 0)
    (Op.bitWrite true c.cnt_o 0#32 (Op.not (Op.slice 0 1 a))).toNat
  rw [cnt, w1]
  have h := First.single (scan r.Mode a) 0 1
  rw [s0] at h
  simpa using h

theorem dut_correct (h0 : 0 < r.Width.toNat) (h1 : r.Width.toNat < 2 ^ 31)
    (a : BitVec (W_in_i r)) (c : Choices r) :
    Correct r.Width.toNat (scan r.Mode a) (run r ⟨a⟩ c).out.empty_o
      (run r ⟨a⟩ c).out.cnt_o.toNat := by
  by_cases h : 1 < r.Width.toNat
  · exact dut_correct_tree (sizes r h h1) h1 a c
  · exact dut_correct_one (BitVec.eq_of_toNat_eq (by simp; omega)) a c

/-! ### Well-formedness

The obligations of the translation: every index exists, every node has one driver, and the
nodes form no combinational loop. -/

theorem has_tree (hd : gen_degenerate_lzc r = 0#1) : 1 < r.Width.toNat := by
  rcases Nat.lt_or_ge 1 r.Width.toNat with h | h
  · exact h
  · simp [gen_degenerate_lzc, BitVec.ule, h] at hd

theorem has_no_tree (h0 : 0 < r.Width.toNat) (hd : gen_degenerate_lzc r = 1#1) :
    r.Width = 1#32 := by
  have : r.Width.toNat ≤ 1 := (ofBool_decide_eq_one _).mp hd
  exact BitVec.eq_of_toNat_eq (by simp; omega)

/-- The level of the node at position `e`, and the number of the node in it. -/
theorem node_level (l k : Nat) (hk : k < 2 ^ l) :
    Nat.log2 (node l k + 1) = l ∧ node l k + 1 - 2 ^ Nat.log2 (node l k + 1) = k := by
  have h := Nat.two_pow_pos l
  have e : node l k + 1 = 2 ^ l + k := by unfold node; omega
  have : Nat.log2 (node l k + 1) = l := by
    rw [e, Nat.log2_eq_iff (by omega), Nat.pow_succ]; omega
  rw [this, e]; omega

/-- The driver of the node at position `e`: its number in the source, and the iterations of the
loops around it. -/
def owner (n w e : Nat) : List Nat :=
  let l := Nat.log2 (e + 1)
  let k := e + 1 - 2 ^ l
  if l + 1 = n then
    if 2 * k + 1 < w then [0, l, k] else if 2 * k + 1 = w then [1, l, k] else [2, l, k]
  else [3, l, k]

section
include z

theorem at_position (l k : Nat) (hl : l < count_level r)
    (hk : k < count_k r (BitVec.ofNat 32 l)) :
    at_ (BitVec.ofNat 32 l) (BitVec.ofNat 32 k) = BitVec.ofNat 32 (node l k) ∧
      l < n ∧ k < 2 ^ l ∧ node l k + 1 < 2 ^ n ∧ node l k < 2 ^ 31 := by
  rw [z.count_level] at hl
  rw [count_k_eq z l hl] at hk
  exact ⟨at_eq l k (by have := z.small; omega), hl, hk, node_lt hl hk, node_lt_31 z l k hl hk⟩

theorem at_inRange (l k : Nat) (hl : l < count_level r)
    (hk : k < count_k r (BitVec.ofNat 32 l)) :
    inRange (W_sel_nodes r) 32 true (at_ (BitVec.ofNat 32 l) (BitVec.ofNat 32 k)) := by
  obtain ⟨e, -, -, h1, h2⟩ := at_position z l k hl hk
  have := Nat.pow_le_pow_right (n := 2) (by omega) z.small
  rw [e, z.sel_nodes]; exact inRange_ofNat_32 (by omega) this

theorem at_owner (l k : Nat) (hl : l < count_level r)
    (hk : k < count_k r (BitVec.ofNat 32 l)) :
    owner n r.Width.toNat (position true (at_ (BitVec.ofNat 32 l) (BitVec.ofNat 32 k))) =
      if l + 1 = n then
        if 2 * k + 1 < r.Width.toNat then [0, l, k]
        else if 2 * k + 1 = r.Width.toNat then [1, l, k] else [2, l, k]
      else [3, l, k] := by
  obtain ⟨e, -, h1, -, h2⟩ := at_position z l k hl hk
  obtain ⟨g1, g2⟩ := node_level l k h1
  rw [e, position_ofNat_32 _ h2, owner]
  rw [g2, g1]

/-- The two children of an inner node. -/
theorem children (l k : Nat) (hl : l < count_level r)
    (hn : g_last_level r (BitVec.ofNat 32 l) = 0#1) (hk : k < count_k r (BitVec.ofNat 32 l)) :
    lower (BitVec.ofNat 32 l) (BitVec.ofNat 32 k) = BitVec.ofNat 32 (node (l + 1) (2 * k)) ∧
      l + 1 < n ∧ 2 * k + 1 < 2 ^ (l + 1) ∧ node l k < node (l + 1) (2 * k) ∧
      node (l + 1) (2 * k + 1) + 1 < 2 ^ n ∧ node (l + 1) (2 * k + 1) < 2 ^ 31 := by
  obtain ⟨-, h1, h2, -, -⟩ := at_position z l k hl hk
  rw [last_level_eq z l h1] at hn
  have h3 : l + 1 < n := by
    by_cases h : l + 1 = n
    · simp [h] at hn
    · omega
  have h4 : 2 * k + 1 < 2 ^ (l + 1) := by rw [Nat.pow_succ]; omega
  refine ⟨lower_eq l k (by have := z.small; omega), h3, h4, ?_, node_lt h3 h4,
    node_lt_31 z _ _ h3 h4⟩
  have := Nat.two_pow_pos l
  unfold node; rw [Nat.pow_succ]; omega

/-- The input bits that a leaf reads. -/
theorem leaf_inRange (k j : Nat) (hj : 2 * k + j < r.Width.toNat) (h31 : r.Width.toNat < 2 ^ 31) :
    inRange (W_in_i r) 32 true (BitVec.ofNat 32 (2 * k + j)) :=
  inRange_ofNat_32 (by rw [z.in_i]; exact hj) (by rw [z.in_i]; omega)

end

theorem dut_wf (h0 : 0 < r.Width.toNat) (h1 : r.Width.toNat < 2 ^ 31) : wf r := by
  have hs := toNat_sub_one h0
  have hi : W_in_i r = r.Width.toNat := by unfold W_in_i msb_in_i; exact rangeWidth_sub_one h0 h1
  have sz : gen_degenerate_lzc r = 0#1 → Sizes r (NumLevels r).toNat :=
    fun hd => sizes r (has_tree hd) h1
  have lt : ∀ l, Sizes r (NumLevels r).toNat → l < count_level r → l < (NumLevels r).toNat :=
    fun l z hl => by rwa [z.count_level] at hl
  have leaf : ∀ l k, Sizes r (NumLevels r).toNat → l < count_level r →
      k < count_k r (BitVec.ofNat 32 l) → 2 * k + 1 < 2 ^ 31 := fun l k z hl hk =>
    leaf_lt z l k (lt l z hl) (by rwa [count_k_eq z l (lt l z hl)] at hk)
  have sel : gen_degenerate_lzc r = 0#1 → rangeDesc (msb_sel_nodes r) 0#32 := fun hd => by
    unfold msb_sel_nodes; rw [pow2_unsigned]
    exact rangeDesc_ofNat_sub_one _ (Nat.two_pow_pos _)
      (Nat.pow_le_pow_right (by omega) (sz hd).small)
  have cnt : rangeDesc (msb_cnt_o r) 0#32 ∧ 0 < W_cnt_o r := by
    by_cases h : 1 < r.Width.toNat
    · have z := sizes r h h1
      have := z.small
      refine ⟨?_, by rw [z.cnt_o]; exact z.pos⟩
      unfold msb_cnt_o CntWidth; rw [idx_width_eq _ h]
      exact rangeDesc_sub_one z.pos (by show (NumLevels r).toNat < _; omega)
    · have hw : r.Width = 1#32 := BitVec.eq_of_toNat_eq (by simp; omega)
      unfold W_cnt_o msb_cnt_o CntWidth; rw [hw]; decide
  refine ⟨rangeDesc_sub_one h0 h1, ?_, fun _ => rangeDesc_sub_one h0 h1, fun hd => (sz hd).pos, ?_,
    ?_, ?_, ?_, sel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hd _ _ _ _ _ _ => (sz hd).pos,
    ?_, cnt.1, ?_, ?_, ?_, ?_⟩
  -- The bits of `in_i` in `flip_vector`, and the elements of `index_lut`.
  · intro _ _ i hi'
    have hi' : i < r.Width.toNat := hi'
    rw [inRange_unsigned, hi]
    simp only [Op.sub, Op.const, BitVec.toNat_sub (r.Width - 1#32), hs, BitVec.toNat_ofNat]
    omega
  · intro _ j hj
    exact inRange_ofNat_32 (by rw [hi]; exact hj) (by omega)
  · intro _
    exact ⟨fun e => [0, e], fun j hj => by
      have hj : j < r.Width.toNat := hj
      rw [position_ofNat_32 j (by omega)]⟩
  -- The nodes of the last level: `g_reduce`, `g_base` and `g_out_of_range`.
  · intro hd l hl _ k hk hc
    have z := sz hd
    rw [reduce_eq z k (leaf l k z hl hk), ofBool_decide_eq_one] at hc
    rw [twice_eq]; exact leaf_inRange z k 0 (by omega) h1
  · intro hd l hl _ k hk hc
    have z := sz hd
    rw [reduce_eq z k (leaf l k z hl hk), ofBool_decide_eq_one] at hc
    rw [twice_eq, succ_eq]; exact leaf_inRange z k 1 (by omega) h1
  · intro hd l hl _ k hk _
    exact at_inRange (sz hd) l k hl hk
  · intro hd l hl _ k hk hc
    have z := sz hd
    rw [base_eq z k (leaf l k z hl hk), ofBool_decide_eq_one] at hc
    rw [twice_eq]; exact leaf_inRange z k 0 (by omega) h1
  · intro hd l hl _ k hk _
    exact at_inRange (sz hd) l k hl hk
  · intro hd l hl _ k hk _
    exact at_inRange (sz hd) l k hl hk
  -- The nodes of the other levels.
  · intro hd l hl hn k hk
    obtain ⟨e, h2, h3, -, h4, h5⟩ := children (sz hd) l k hl hn hk
    have := Nat.pow_le_pow_right (n := 2) (by omega) (sz hd).small
    show inRange _ 32 true (lower _ _)
    rw [e, (sz hd).sel_nodes]
    exact inRange_ofNat_32 (by unfold node at *; omega) this
  · intro hd l hl hn k hk
    obtain ⟨e, h2, h3, -, h4, h5⟩ := children (sz hd) l k hl hn hk
    have := Nat.pow_le_pow_right (n := 2) (by omega) (sz hd).small
    show inRange _ 32 true (Op.add (lower _ _) (Op.const 32 1))
    rw [e, succ_eq, (sz hd).sel_nodes]
    exact inRange_ofNat_32 (by unfold node at *; omega) this
  · intro hd l hl _ k hk
    exact at_inRange (sz hd) l k hl hk
  -- Every node has one driver.
  · intro hd
    have z := sz hd
    have last : ∀ l, l < count_level r → g_last_level r (BitVec.ofNat 32 l) = 1#1 →
        l + 1 = (NumLevels r).toNat := fun l hl hn => by
      rwa [last_level_eq z l (lt l z hl), ofBool_decide_eq_one] at hn
    refine ⟨owner (NumLevels r).toNat r.Width.toNat, ?_, ?_, ?_, ?_⟩
    · intro l hl hn k hk hc
      rw [reduce_eq z k (leaf l k z hl hk), ofBool_decide_eq_one] at hc
      refine (at_owner z l k hl hk).trans ?_
      rw [ite_eq_left (last l hl hn), ite_eq_left hc]
    · intro l hl hn k hk hc
      rw [base_eq z k (leaf l k z hl hk), ofBool_decide_eq_one] at hc
      refine (at_owner z l k hl hk).trans ?_
      rw [ite_eq_left (last l hl hn), ite_eq_right (by omega), ite_eq_left hc]
    · intro l hl hn k hk hc
      rw [out_eq z k (leaf l k z hl hk), ofBool_decide_eq_one] at hc
      refine (at_owner z l k hl hk).trans ?_
      rw [ite_eq_left (last l hl hn), ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro l hl hn k hk
      have := (children z l k hl hn hk).2.1
      refine (at_owner z l k hl hk).trans ?_
      rw [ite_eq_right (by omega)]
  -- A node reads nodes at higher positions only.
  · intro hd
    have z := sz hd
    refine ⟨fun e => 2 ^ (NumLevels r).toNat - e, ?_, ?_⟩
    · intro l hl hn k hk
      obtain ⟨e, h2, h3, h4, h5, h6⟩ := children z l k hl hn hk
      obtain ⟨g, -, -, -, g1⟩ := at_position z l k hl hk
      show _ - position true (lower _ _) < _ - position true (at_ _ _)
      have h7 : node (l + 1) (2 * k + 1) = node (l + 1) (2 * k) + 1 := rfl
      rw [e, g, position_ofNat_32 _ (by omega), position_ofNat_32 _ g1]; omega
    · intro l hl hn k hk
      obtain ⟨e, h2, h3, h4, h5, h6⟩ := children z l k hl hn hk
      obtain ⟨g, -, -, -, g1⟩ := at_position z l k hl hk
      show _ - position true (Op.add (lower _ _) (Op.const 32 1)) < _ - position true (at_ _ _)
      have h7 : node (l + 1) (2 * k + 1) = node (l + 1) (2 * k) + 1 := rfl
      rw [e, g, succ_eq, position_ofNat_32 _ (by omega), position_ofNat_32 _ g1]; omega
  -- The bits that the outputs read.
  · intro hd
    unfold msb_in_i; rw [has_no_tree h0 hd]; decide
  · intro _
    exact inRange_ofNat_32 (k := 0) cnt.2 (by
      by_cases h : 1 < r.Width.toNat
      · have z := sizes r h h1; have := z.small; rw [z.cnt_o]; omega
      · have hw : r.Width = 1#32 := BitVec.eq_of_toNat_eq (by simp; omega)
        unfold W_cnt_o msb_cnt_o CntWidth; rw [hw]; decide)
  · intro hd
    rw [(sz hd).sel_nodes]
    exact inRange_ofNat_32 (k := 0) (Nat.two_pow_pos _)
      (Nat.pow_le_pow_right (by omega) (sz hd).small)
  · intro hd
    rw [(sz hd).repl]; exact (sz hd).pos
  · intro hd
    exact ⟨sel hd, by decide, by decide, sel hd⟩

end Dut

/-! ## The spec -/

section Spec
open Gen.cc_lzc_spec

/-- The width of the count holds `Width - 1`, and 1 for `Width = 1`. -/
theorem spec_widths (q : Params) (h0 : 0 < q.Width.toNat) (h1 : q.Width.toNat < 2 ^ 31) :
    W_in_i q = q.Width.toNat ∧ W_cnt_o q = (CntWidth q).toNat ∧ 0 < (CntWidth q).toNat ∧
      (CntWidth q).toNat ≤ 31 ∧ q.Width.toNat ≤ 2 ^ (CntWidth q).toNat := by
  have hi : W_in_i q = q.Width.toNat := by unfold W_in_i msb_in_i; exact rangeWidth_sub_one h0 h1
  by_cases h : 1 < q.Width.toNat
  · have z := sizes ⟨q.Width, q.Mode⟩ h h1
    have e : CntWidth q = Gen.cc_lzc.NumLevels ⟨q.Width, q.Mode⟩ := idx_width_eq _ h
    refine ⟨hi, ?_, ?_, ?_, ?_⟩
    · unfold W_cnt_o msb_cnt_o
      exact rangeWidth_sub_one (by rw [e]; exact z.pos)
        (by rw [e]; have := z.small; omega)
    · rw [e]; exact z.pos
    · rw [e]; exact z.small
    · rw [e]; exact z.fits
  · have hw : q.Width = 1#32 := BitVec.eq_of_toNat_eq (by simp; omega)
    have e : CntWidth q = 1#32 := by unfold CntWidth; rw [hw]; rfl
    refine ⟨hi, ?_, ?_, ?_, ?_⟩
    · unfold W_cnt_o msb_cnt_o; rw [e]; rfl
    · rw [e]; decide
    · rw [e]; decide
    · rw [e, hw]; decide

/-- The signal `scan` of the spec. -/
def specScan (q : Params) (a c : BitVec (W_in_i q)) : BitVec (W_in_i q) :=
  Op.forUp (count_i q) c fun i s => Op.bitWrite false s i
    (Op.mux (Op.eq q.Mode Gen.cc_pkg.LZC_LEADING_ZERO_CNT)
      (Op.bitRead false a (Op.sub (Op.sub q.Width (Op.const 32 1)) i)) (Op.bitRead false a i))

/-- The value of `cnt_o` if there is no one. -/
def specLast (q : Params) : BitVec (W_cnt_o q) :=
  Op.resize (W_cnt_o q) (Op.mux (Op.eq q.Width (Op.const 32 1))
    (Op.resize (max (CntWidth q).toNat (W_cnt_o q))
      (Op.sresize (CntWidth q).toNat (Op.const 32 1)))
    (Op.resize (max (CntWidth q).toNat (W_cnt_o q))
      (Op.resize (CntWidth q).toNat (Op.sub q.Width (Op.const 32 1)))))

/-- One iteration of the loop of the spec over `found`, `cnt_o` and `empty_o`. -/
def specStep (q : Params) (t : BitVec (W_in_i q)) (i : BitVec 32)
    (s : BitVec 1 × BitVec (W_cnt_o q) × BitVec 1) : BitVec 1 × BitVec (W_cnt_o q) × BitVec 1 :=
  let c := Op.and (Op.not s.1) (Op.bitRead false t i)
  (Op.mux c (Op.const 1 1) s.1,
    Op.mux c (Op.resize (W_cnt_o q) (Op.resize (CntWidth q).toNat i)) s.2.1,
    Op.mux c (Op.const 1 0) s.2.2)

theorem spec_eq (q : Params) (a c : BitVec (W_in_i q)) :
    (run q ⟨a⟩ ⟨c⟩).out =
      let s := Op.forUp (count_i_1 q) (Op.const 1 0, specLast q, Op.const 1 1)
        (specStep q (specScan q a c))
      ⟨s.2.1, s.2.2⟩ := rfl

variable {q : Params} (h0 : 0 < q.Width.toNat) (h1 : q.Width.toNat < 2 ^ 31)
include h0 h1

theorem specScan_bit (a c : BitVec (W_in_i q)) (j : Nat) (hj : j < q.Width.toNat) :
    (specScan q a c).getLsbD j = scan q.Mode a j := by
  have hw := (spec_widths q h0 h1).1
  have hs := toNat_sub_one h0
  unfold specScan Op.forUp Op.eq
  rw [show count_i q = q.Width.toNat from rfl]
  apply forUpLoop_write _ (BitVec.getLsbD · j) _ j _ _ hj
  · intro x
    dsimp only
    have e : (Op.sub (Op.sub q.Width (Op.const 32 1)) (BitVec.ofNat 32 j)).toNat =
        W_in_i q - 1 - j := by
      simp only [Op.sub, Op.const, BitVec.toNat_sub (q.Width - 1#32), hs, BitVec.toNat_ofNat]
      omega
    have e' : j % 2 ^ 32 = j := Nat.mod_eq_of_lt (by omega)
    rw [bitWrite_unsigned, bitRead_unsigned, bitRead_unsigned, mux_ofBool, e,
      BitVec.toNat_ofNat, e', getLsbD_setBit _ _ _ _ (by omega), ite_eq_left rfl, scan]
    by_cases hm : q.Mode = 1#1
    · have : (q.Mode == Gen.cc_pkg.LZC_LEADING_ZERO_CNT) = true := by rw [hm]; rfl
      rw [ite_eq_left this, ite_eq_left hm]; simp [hw, hj]
    · have : ¬ (q.Mode == Gen.cc_pkg.LZC_LEADING_ZERO_CNT) = true := by
        rw [beq_iff_eq]; exact hm
      rw [ite_eq_right this, ite_eq_right hm]; simp [hw, hj]
  · intro m h2 h3 x
    dsimp only
    rw [bitWrite_unsigned, getLsbD_setBit _ _ _ _ (by omega), ite_eq_right]
    simp; omega

theorem specLast_eq :
    (specLast q).toNat = if q.Width.toNat = 1 then 1 else q.Width.toNat - 1 := by
  obtain ⟨-, hc, c0, c1, c2⟩ := spec_widths q h0 h1
  have p := Nat.pow_le_pow_right (n := 2) (by omega) c0
  unfold specLast Op.eq
  rw [mux_ofBool]
  by_cases h : q.Width.toNat = 1
  · have : (q.Width == Op.const 32 1) = true := by
      rw [beq_iff_eq]; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have one : Op.sresize (CntWidth q).toNat (Op.const 32 1) = 1#(CntWidth q).toNat := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [Op.sresize, Op.const, BitVec.getLsbD_signExtend, hi, decide_true,
        Bool.true_and, show i < 32 by omega, ite_true]
      simp [BitVec.getLsbD_one, hi]
    rw [ite_eq_left this, ite_eq_left h, one]
    simp only [Op.resize, BitVec.toNat_setWidth, hc, Nat.max_self, BitVec.toNat_ofNat, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · have : ¬ (q.Width == Op.const 32 1) = true := by
      rw [beq_iff_eq]; intro e; apply h; rw [e]; rfl
    rw [ite_eq_right this, ite_eq_right h]
    simp only [Op.resize, Op.sub, Op.const, BitVec.toNat_setWidth, hc, Nat.max_self,
      toNat_sub_one h0, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)

/-- After `i` iterations of its loop, the spec has found the first one among `i` bits. -/
theorem spec_correct (a c : BitVec (W_in_i q)) :
    Correct q.Width.toNat (scan q.Mode a) (run q ⟨a⟩ ⟨c⟩).out.empty_o
      (run q ⟨a⟩ ⟨c⟩).out.cnt_o.toNat := by
  obtain ⟨hw, hc, c0, c1, c2⟩ := spec_widths q h0 h1
  rw [spec_eq]
  dsimp only
  have inv := forUpLoop_inv (fun k s => specStep q (specScan q a c) (BitVec.ofNat 32 k) s)
    (fun i s => s.2.2 = ~~~s.1 ∧
      First (scan q.Mode a) 0 i (if q.Width.toNat = 1 then 1 else q.Width.toNat - 1)
        (s.1.getLsbD 0) s.2.1.toNat)
    q.Width.toNat (Op.const 1 0, specLast q, Op.const 1 1)
    ⟨by dsimp only [Op.const]; decide, .inr ⟨by simp, specLast_eq h0 h1, fun j _ h => by omega⟩⟩
    (fun i hi ⟨found, cnt, empty⟩ ⟨e, h⟩ => by
      have e' : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
      have hcnt : (Op.resize (W_cnt_o q) (Op.resize (CntWidth q).toNat
          (BitVec.ofNat 32 i))).toNat = i := by
        simp only [Op.resize, BitVec.toNat_setWidth, hc, BitVec.toNat_ofNat, e', Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      dsimp only at e h
      subst e
      simp only [specStep, bitRead_unsigned, BitVec.toNat_ofNat, e', specScan_bit h0 h1 a c i hi]
      have one := First.single (scan q.Mode a) i
        (if q.Width.toNat = 1 then 1 else q.Width.toNat - 1)
      have next := h.merge one (by omega) (by omega)
      rcases bv1_cases found with rfl | rfl <;> cases hs : scan q.Mode a i
      · have none : cnt.toNat = if q.Width.toNat = 1 then 1 else q.Width.toNat - 1 := by
          rcases h with ⟨h, _⟩ | ⟨_, h, _⟩
          · simp at h
          · exact h
        refine ⟨rfl, ?_⟩
        show First _ 0 (i + 1) _ false cnt.toNat
        rw [none]; simpa [hs] using next
      · refine ⟨rfl, ?_⟩
        show First _ 0 (i + 1) _ true (Op.resize (W_cnt_o q) (Op.resize (CntWidth q).toNat
          (BitVec.ofNat 32 i))).toNat
        rw [hcnt]; simpa [hs] using next
      · exact ⟨rfl, by simpa [hs] using next⟩
      · exact ⟨rfl, by simpa [hs] using next⟩)
  obtain ⟨e, h⟩ := inv
  unfold Correct Op.forUp
  rw [show count_i_1 q = q.Width.toNat from rfl, e]
  simpa using h

theorem spec_wf : wf q := by
  obtain ⟨hw, -, c0, -, -⟩ := spec_widths q h0 h1
  have hs := toNat_sub_one h0
  refine ⟨rangeDesc_sub_one h0 h1, fun i hi => ?_, fun i hi => ?_, c0, fun i hi => ?_⟩ <;>
    have hi : i < q.Width.toNat := hi
  · rw [inRange_unsigned, hw]
    simp only [Op.sub, Op.const, BitVec.toNat_sub (q.Width - 1#32), hs, BitVec.toNat_ofNat]
    omega
  all_goals rw [inRange_unsigned, hw, BitVec.toNat_ofNat]; omega

end Spec

/-! ## The propositions -/

/-- The legality of the spec, as bounds on `Width`. -/
theorem legal_iff (w : BitVec 32) (m : BitVec 1) :
    Gen.cc_lzc_spec.prop.legal_width ⟨w, m⟩ = 1#1 ↔ 0 < w.toNat ∧ w.toNat < 2 ^ 31 := by
  simp only [Gen.cc_lzc_spec.prop.legal_width, Op.and, Op.ult, Op.ule, Op.const]
  have hz : (BitVec.ofNat 32 0).toNat = 0 := rfl
  have hm : (BitVec.ofNat 32 2147483647).toNat = 2147483647 := rfl
  simp only [BitVec.ult, BitVec.ule, hz, hm]
  by_cases a : 0 < w.toNat <;> by_cases b : w.toNat ≤ 2147483647 <;>
    simp [a, b] <;> omega

theorem domain : Propositions.domain := by
  intro p hl
  obtain ⟨h0, h1⟩ := (legal_iff p.Width p.Mode).mp hl
  exact ⟨spec_wf h0 h1, ⟨0⟩, ⟨0⟩, rfl⟩

/-- `Width = 1` is legal, and `domain` gives it an input. -/
theorem legal_nonempty : Propositions.legal_nonempty :=
  have h : Gen.pf_domain.prop.i_spec.legal_width ⟨1#32, 0#1⟩ = 1#1 := by decide
  ⟨⟨1#32, 0#1⟩, h, domain _ h⟩

theorem domain_determinism : Propositions.domain_determinism := by
  intro p hl
  obtain ⟨h0, h1⟩ := (legal_iff p.Width p.Mode).mp hl
  exact ⟨⟨spec_wf h0 h1, spec_wf h0 h1⟩, hl⟩

/-- Two correct pairs of outputs are equal. -/
theorem Correct.unique {w : Nat} {t : Nat → Bool} {e e' : BitVec 1} {x x' : Nat}
    (h : Correct w t e x) (h' : Correct w t e' x') : e = e' ∧ x = x' := by
  obtain ⟨h1, h2⟩ := First.unique h h'
  refine ⟨?_, h2⟩
  rcases bv1_cases e with rfl | rfl <;> rcases bv1_cases e' with rfl | rfl <;> simp_all

/-- Equal values resize to equal values. -/
theorem resize_congr {w v u : Nat} {x : BitVec w} {y : BitVec v} (h : x.toNat = y.toNat) :
    Op.resize u x = Op.resize u y :=
  BitVec.eq_of_toNat_eq (by simp only [Op.resize, BitVec.toNat_setWidth, h])

theorem determinism : Propositions.determinism := by
  intro p ⟨hl, _⟩
  obtain ⟨h0, h1⟩ := (legal_iff p.Width p.Mode).mp hl
  refine ⟨⟨spec_wf h0 h1, spec_wf h0 h1⟩, fun i c => ?_⟩
  show (Gen.pf_determinism.run p i c).prop.pf_outputs_equal = 1#1
  rw [Gen.pf_determinism.run]
  dsimp only
  obtain ⟨he, hx⟩ := (spec_correct (q := Gen.pf_determinism.i_a.params p) h0 h1
    (Op.resize _ i.in_in_i) c.i_a__scan).unique
    (spec_correct (q := Gen.pf_determinism.i_b.params p) h0 h1 (Op.resize _ i.in_in_i)
      c.i_b__scan)
  rw [Op.eq, ofBool_beq_eq_one, he]
  rw [resize_congr hx]

theorem conformance : Propositions.conformance := by
  intro p hl
  obtain ⟨h0, h1⟩ := (legal_iff p.Width p.Mode).mp hl
  refine ⟨⟨dut_wf h0 h1, spec_wf h0 h1⟩, fun i c => ?_⟩
  have widths : Gen.cc_lzc.W_in_i (Gen.pf_conformance.i_dut.params p) =
      Gen.cc_lzc_spec.W_in_i (Gen.pf_conformance.i_spec.params p) := by
    unfold Gen.cc_lzc.W_in_i Gen.cc_lzc_spec.W_in_i; rfl
  have input : scan p.Mode (Op.resize (Gen.cc_lzc.W_in_i (Gen.pf_conformance.i_dut.params p))
      i.in_in_i) = scan p.Mode (Op.resize (Gen.cc_lzc_spec.W_in_i
        (Gen.pf_conformance.i_spec.params p)) i.in_in_i) := by rw [widths]
  have dut := dut_correct (r := Gen.pf_conformance.i_dut.params p) h0 h1
    (Op.resize _ i.in_in_i) ⟨c.i_dut__in_tmp, c.i_dut__index_lut, c.i_dut__sel_nodes,
      c.i_dut__index_nodes, c.i_dut__cnt_o⟩
  have spec := spec_correct (q := Gen.pf_conformance.i_spec.params p) h0 h1
    (Op.resize _ i.in_in_i) c.i_spec__scan
  change Correct p.Width.toNat (scan p.Mode _) _ _ at dut spec
  rw [input] at dut
  obtain ⟨he, hx⟩ := dut.unique spec
  constructor
  · show (Gen.pf_conformance.run p i c).prop.pf_equal_cnt_o = 1#1
    rw [Gen.pf_conformance.run]
    dsimp only
    rw [Op.eq, ofBool_beq_eq_one]
    exact resize_congr hx
  · show (Gen.pf_conformance.run p i c).prop.pf_equal_empty_o = 1#1
    rw [Gen.pf_conformance.run]
    dsimp only
    rw [Op.eq, ofBool_beq_eq_one]
    exact he

end Proofs
