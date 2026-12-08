import Surface.Spec.Sign
import Mathlib.Tactic.IntervalCases

/-!
# Lemmas about the building blocks of the specification

General-purpose facts about the definitions of `Surface/Spec`, with the hashes in the monad `Id`:
any deterministic hash family, no cryptographic assumption.

Plan: `fv/plans/lemmas.md` (L2, OTS2, functional theorems).

Every statement about a computation in `Id` is written with `Id.run`, so that both sides of an
equation have the plain result type.

Sections:

- counter search: `searchFrom` and `smallestCounter` return the least successful counter;
- Merkle trees: `subtree`, `prunedSubtree` and `foldPath`, through the pure node functions
  `merkleNode` and `prunedNode`;
- chains: composition (L2);
- bits: `bit`, `bits`, digits and FORS indices;
- positions: `position`, the path of positions `pathPosition` of an index `J`, live positions;
- signer components: `xmssTree`, `otsSign`, `xmssSign`, `forsSign`, `findRandomizer`,
  `signDetail` and `sign`;
- verifier components: the parts of `verifySignature`;
- codec: `Signature.decode` and `PublicKey.decode` invert the encodings, and sizes.
-/

namespace Bonsai.SpecLemmas

open Surface.Spec

/-! ## Counter search -/

section Search

variable {α : Type} (attempt : UInt32 → Id (Option α))

/-- With no fuel the search fails. -/
theorem searchFrom_zero (c : UInt32) : (searchFrom attempt 0 c).run = none := rfl

/-- One step of the search: the result at `c` if `attempt c` gives one, and otherwise the search
from `c + 1` with one counter fewer. -/
theorem searchFrom_succ (fuel : Nat) (c : UInt32) :
    (searchFrom attempt (fuel + 1) c).run =
      match (attempt c).run with
      | some result => some (c, result)
      | none => (searchFrom attempt fuel (c + 1)).run := rfl

private theorem add_ofNat_succ (c : UInt32) (j : Nat) :
    c + UInt32.ofNat (j + 1) = c + 1 + UInt32.ofNat j := by
  rw [UInt32.ofNat_add, UInt32.add_assoc, UInt32.add_comm (UInt32.ofNat j)]
  rfl

private theorem add_ofNat_zero (c : UInt32) : c + UInt32.ofNat 0 = c := by simp

/-- `searchFrom` returns `none` exactly when none of the `fuel` counters from `c` succeeds. -/
theorem searchFrom_eq_none (fuel : Nat) (c : UInt32) :
    (searchFrom attempt fuel c).run = none ↔
      ∀ j < fuel, (attempt (c + UInt32.ofNat j)).run = none := by
  induction fuel generalizing c with
  | zero => simp [searchFrom_zero]
  | succ fuel ih =>
    rw [searchFrom_succ]
    cases hc : (attempt c).run with
    | some r =>
      simp only [reduceCtorEq, false_iff]
      intro h
      have := h 0 (Nat.succ_pos _)
      rw [add_ofNat_zero, hc] at this
      cases this
    | none =>
      simp only
      rw [ih]
      constructor
      · intro h j hj
        cases j with
        | zero => rw [add_ofNat_zero]; exact hc
        | succ j => rw [add_ofNat_succ]; exact h j (Nat.lt_of_succ_lt_succ hj)
      · intro h j hj
        rw [← add_ofNat_succ]
        exact h (j + 1) (Nat.succ_lt_succ hj)

/-- `searchFrom` returns the first counter from `c` that succeeds, with its result: the counter
`c + j` for the least `j < fuel` at which `attempt` gives a result. -/
theorem searchFrom_eq_some (fuel : Nat) (c c' : UInt32) (r : α) :
    (searchFrom attempt fuel c).run = some (c', r) ↔
      ∃ j < fuel, c' = c + UInt32.ofNat j ∧ (attempt c').run = some r ∧
        ∀ i < j, (attempt (c + UInt32.ofNat i)).run = none := by
  induction fuel generalizing c with
  | zero => simp [searchFrom_zero]
  | succ fuel ih =>
    rw [searchFrom_succ]
    cases hc : (attempt c).run with
    | some r' =>
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨0, Nat.succ_pos _, (add_ofNat_zero c).symm, hc, by simp⟩
      · rintro ⟨j, -, rfl, hr, hlt⟩
        cases j with
        | zero =>
          rw [add_ofNat_zero] at hr ⊢
          rw [hc] at hr
          exact ⟨rfl, Option.some.inj hr⟩
        | succ j =>
          have := hlt 0 (Nat.succ_pos _)
          rw [add_ofNat_zero, hc] at this
          cases this
    | none =>
      simp only
      rw [ih]
      constructor
      · rintro ⟨j, hj, rfl, hr, hlt⟩
        refine ⟨j + 1, Nat.succ_lt_succ hj, (add_ofNat_succ c j).symm, hr, ?_⟩
        intro i hi
        cases i with
        | zero => rw [add_ofNat_zero]; exact hc
        | succ i => rw [add_ofNat_succ]; exact hlt i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨j, hj, rfl, hr, hlt⟩
        cases j with
        | zero =>
          rw [add_ofNat_zero, hc] at hr
          cases hr
        | succ j =>
          refine ⟨j, Nat.lt_of_succ_lt_succ hj, add_ofNat_succ c j, hr, ?_⟩
          intro i hi
          rw [← add_ofNat_succ]
          exact hlt (i + 1) (Nat.succ_lt_succ hi)

private theorem zero_add_ofNat_toNat (c : UInt32) : 0 + UInt32.ofNat c.toNat = c := by simp

/-- `smallestCounter` is exhausted exactly when no counter succeeds. -/
theorem smallestCounter_eq_none :
    (smallestCounter attempt).run = none ↔ ∀ c : UInt32, (attempt c).run = none := by
  unfold smallestCounter
  rw [searchFrom_eq_none]
  constructor
  · intro h c
    have := h c.toNat c.toNat_lt
    rwa [zero_add_ofNat_toNat] at this
  · intro h j _
    exact h _

/-- `smallestCounter` returns the least counter at which `attempt` gives a result, with that
result. -/
theorem smallestCounter_eq_some (c : UInt32) (r : α) :
    (smallestCounter attempt).run = some (c, r) ↔
      (attempt c).run = some r ∧ ∀ c' < c, (attempt c').run = none := by
  unfold smallestCounter
  rw [searchFrom_eq_some]
  constructor
  · rintro ⟨j, hj, rfl, hr, hlt⟩
    refine ⟨hr, ?_⟩
    intro c' hc'
    have hlt' : c'.toNat < j := by
      have := UInt32.lt_iff_toNat_lt.mp hc'
      simpa [Nat.mod_eq_of_lt hj] using this
    have := hlt c'.toNat hlt'
    rwa [zero_add_ofNat_toNat] at this
  · rintro ⟨hr, hlt⟩
    refine ⟨c.toNat, c.toNat_lt, (zero_add_ofNat_toNat c).symm, hr, ?_⟩
    intro i hi
    apply hlt
    rw [UInt32.lt_iff_toNat_lt]
    have : i % 4294967296 = i := Nat.mod_eq_of_lt (Nat.lt_trans hi c.toNat_lt)
    simpa [this] using hi

end Search

/-! ## Merkle trees -/

section Merkle

variable (leaf : Nat → Id Node) (parent : Nat → Nat → Node → Node → Id Node)

/-- The node at height `h` and index `i` of the tree with leaves `leaf` and parents `parent`. -/
def merkleNode : (h i : Nat) → Node
  | 0, i => (leaf i).run
  | h + 1, i => (parent (h + 1) i (merkleNode h (2 * i)) (merkleNode h (2 * i + 1))).run

/-- At height 0, `subtree` returns the leaf and the empty path. -/
theorem subtree_zero (x i : Nat) : (subtree leaf parent x 0 i).run = ((leaf i).run, #v[]) := rfl

/-- At height `h + 1`, `subtree` returns the parent of its two children, and the path of the
child selected by bit `h` of `x`, extended by the other child. -/
theorem subtree_succ (x h i : Nat) :
    (subtree leaf parent x (h + 1) i).run =
      ((parent (h + 1) i (subtree leaf parent x h (2 * i)).run.1
          (subtree leaf parent x h (2 * i + 1)).run.1).run,
        if x / 2 ^ h % 2 = 0 then
          (subtree leaf parent x h (2 * i)).run.2.push
            (subtree leaf parent x h (2 * i + 1)).run.1
        else
          (subtree leaf parent x h (2 * i + 1)).run.2.push
            (subtree leaf parent x h (2 * i)).run.1) :=
  rfl

/-- The node that `subtree` returns is the node at height `h` and index `i`. It does not depend on
the selected leaf `x`. -/
theorem subtree_fst (x h i : Nat) :
    (subtree leaf parent x h i).run.1 = merkleNode leaf parent h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => rw [subtree_succ, merkleNode, ih, ih]

/-- The node that `subtree` returns does not depend on the selected leaf. -/
theorem subtree_fst_congr (x y h i : Nat) :
    (subtree leaf parent x h i).run.1 = (subtree leaf parent y h i).run.1 := by
  rw [subtree_fst, subtree_fst]

/-- Folding the empty path returns the node. -/
theorem foldPath_nil (height index : Nat) (node : Node) :
    (foldPath parent height index node []).run = node := rfl

/-- One step of `foldPath`: the low bit of the index orders the node and its sibling. -/
theorem foldPath_cons (height index : Nat) (node sibling : Node) (rest : List Node) :
    (foldPath parent height index node (sibling :: rest)).run =
      (foldPath parent (height + 1) (index / 2)
        (if index % 2 = 0 then (parent (height + 1) (index / 2) node sibling).run
          else (parent (height + 1) (index / 2) sibling node).run) rest).run := by
  by_cases h : index % 2 = 0 <;> simp [foldPath, h]

/-- Folding a path in two parts. -/
theorem foldPath_append (height index : Nat) (node : Node) (l₁ l₂ : List Node) :
    (foldPath parent height index node (l₁ ++ l₂)).run =
      (foldPath parent (height + l₁.length) (index / 2 ^ l₁.length)
        (foldPath parent height index node l₁).run l₂).run := by
  induction l₁ generalizing height index node with
  | nil => simp [foldPath_nil]
  | cons s l₁ ih =>
    rw [List.cons_append, foldPath_cons, ih, foldPath_cons, List.length_cons,
      Nat.div_div_eq_div_mul, ← Nat.pow_succ', Nat.add_right_comm height 1, Nat.add_assoc height]

/-- The authentication path that `subtree` returns for the leaf selected by `x` folds to the node
that it returns. The leaf has index `2^h · i + x mod 2^h`. -/
theorem foldPath_subtree (x h i : Nat) :
    (foldPath parent 0 (2 ^ h * i + x % 2 ^ h) (leaf (2 ^ h * i + x % 2 ^ h)).run
      (subtree leaf parent x h i).run.2.toList).run = merkleNode leaf parent h i := by
  induction h generalizing i with
  | zero => simp [subtree_zero, foldPath_nil, merkleNode, Nat.mod_one]
  | succ h ih =>
    have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
    have hmod : x % 2 ^ (h + 1) = x % 2 ^ h + 2 ^ h * (x / 2 ^ h % 2) := Nat.mod_pow_succ
    have hlt : x % 2 ^ h < 2 ^ h := Nat.mod_lt _ hpos
    rw [subtree_succ, merkleNode]
    by_cases hb : x / 2 ^ h % 2 = 0
    · have hidx : 2 ^ (h + 1) * i + x % 2 ^ (h + 1) = 2 ^ h * (2 * i) + x % 2 ^ h := by
        rw [hmod, hb, Nat.pow_succ, Nat.mul_assoc]; simp
      have hdiv : (2 ^ h * (2 * i) + x % 2 ^ h) / 2 ^ h = 2 * i := by
        rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
      simp only [hb, ite_true, Vector.toList_push, hidx]
      rw [foldPath_append, ih, Vector.length_toList, hdiv, foldPath_cons, foldPath_nil,
        subtree_fst]
      simp
    · have hb1 : x / 2 ^ h % 2 = 1 := by omega
      have hidx : 2 ^ (h + 1) * i + x % 2 ^ (h + 1) = 2 ^ h * (2 * i + 1) + x % 2 ^ h := by
        rw [hmod, hb1, Nat.pow_succ, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]; omega
      have hdiv : (2 ^ h * (2 * i + 1) + x % 2 ^ h) / 2 ^ h = 2 * i + 1 := by
        rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
      simp only [hb, ite_false, Vector.toList_push, hidx]
      rw [foldPath_append, ih, Vector.length_toList, hdiv, foldPath_cons, foldPath_nil,
        subtree_fst]
      have h2 : (2 * i + 1) % 2 = 1 := by omega
      have h3 : (2 * i + 1) / 2 = i := by omega
      simp [h2, h3]

variable (sibling : Nat → Id Node) (built : Nat)

/-- The leftmost node at height `h` of a tree whose leaves are built below the leftmost node at
height `built`, with the right sibling `sibling j` at each height `j` from `built`. -/
def prunedNode : (h : Nat) → Node
  | 0 => merkleNode leaf parent 0 0
  | h + 1 =>
    if h + 1 ≤ built then merkleNode leaf parent (h + 1) 0
    else (parent (h + 1) 0 (prunedNode h) (sibling h).run).run

/-- At height 0, `prunedSubtree` is `subtree` at index 0. -/
theorem prunedSubtree_zero (x : Nat) :
    (prunedSubtree leaf parent sibling built x 0).run = (subtree leaf parent x 0 0).run := rfl

/-- At height `h + 1` above the built height, `prunedSubtree` combines the node below with the
right sibling `sibling h`, which ends the path. Up to the built height it is `subtree`. -/
theorem prunedSubtree_succ (x h : Nat) :
    (prunedSubtree leaf parent sibling built x (h + 1)).run =
      if h + 1 ≤ built then (subtree leaf parent x (h + 1) 0).run
      else
        ((parent (h + 1) 0 (prunedSubtree leaf parent sibling built x h).run.1 (sibling h).run).run,
          (prunedSubtree leaf parent sibling built x h).run.2.push (sibling h).run) := by
  by_cases hb : h + 1 ≤ built <;> simp [prunedSubtree, hb]

/-- Up to the built height, `prunedSubtree` is `subtree` at index 0. -/
theorem prunedSubtree_of_le (x h : Nat) (hle : h ≤ built) :
    (prunedSubtree leaf parent sibling built x h).run = (subtree leaf parent x h 0).run := by
  cases h with
  | zero => rfl
  | succ h => rw [prunedSubtree_succ, ite_eq_left hle]

/-- Up to the built height, the pruned node is the node of the full tree. -/
theorem prunedNode_of_le (h : Nat) (hle : h ≤ built) :
    prunedNode leaf parent sibling built h = merkleNode leaf parent h 0 := by
  cases h with
  | zero => rfl
  | succ h => rw [prunedNode, ite_eq_left hle]

/-- The node that `prunedSubtree` returns is `prunedNode`. It does not depend on the selected
leaf `x`. -/
theorem prunedSubtree_fst (x h : Nat) :
    (prunedSubtree leaf parent sibling built x h).run.1 =
      prunedNode leaf parent sibling built h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [prunedSubtree_succ, prunedNode]
    by_cases hb : h + 1 ≤ built
    · rw [ite_eq_left hb, ite_eq_left hb, subtree_fst]
    · rw [ite_eq_right hb, ite_eq_right hb, ih]

/-- The node that `prunedSubtree` returns does not depend on the selected leaf. -/
theorem prunedSubtree_fst_congr (x y h : Nat) :
    (prunedSubtree leaf parent sibling built x h).run.1 =
      (prunedSubtree leaf parent sibling built y h).run.1 := by
  rw [prunedSubtree_fst, prunedSubtree_fst]

/-- The authentication path that `prunedSubtree` returns for a built leaf `x` folds to the node
that it returns. A leaf is built when `x < 2^built`. -/
theorem foldPath_prunedSubtree (x h : Nat) (hx : x < 2 ^ h) (hbuilt : x < 2 ^ built) :
    (foldPath parent 0 x (leaf x).run
      (prunedSubtree leaf parent sibling built x h).run.2.toList).run =
      prunedNode leaf parent sibling built h := by
  induction h with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    rfl
  | succ h ih =>
    rw [prunedSubtree_succ, prunedNode]
    by_cases hb : h + 1 ≤ built
    · rw [ite_eq_left hb, ite_eq_left hb]
      have := foldPath_subtree leaf parent x (h + 1) 0
      rwa [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hx] at this
    · rw [ite_eq_right hb, ite_eq_right hb]
      have hxh : x < 2 ^ h :=
        Nat.lt_of_lt_of_le hbuilt (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [Vector.toList_push]
      rw [foldPath_append, ih hxh, Vector.length_toList, Nat.div_eq_of_lt hxh, foldPath_cons,
        foldPath_nil]
      simp

end Merkle

/-! ## Chains -/

section Chain

variable (H : Hashes Id) (S : Node) (p : Position) (index : Nat)

/-- A chain from a step to an earlier or equal step is the identity. -/
theorem chain_of_le (X : Node) {start stop : Nat} (h : stop ≤ start) :
    (chain H S p index X start stop).run = X := by
  simp [chain, Nat.sub_eq_zero_of_le h]

/-- L2, chain composition: advancing from step `a` to step `b` and then from `b` to `c` is
advancing from `a` to `c`. -/
theorem chain_chain (X : Node) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (chain H S p index (chain H S p index X a b).run b c).run =
      (chain H S p index X a c).run := by
  have hsplit : List.range' a (c - a) = List.range' a (b - a) ++ List.range' b (c - b) := by
    have h := List.range'_append (s := a) (m := b - a) (n := c - b) (step := 1)
    rw [show a + 1 * (b - a) = b by omega, show b - a + (c - b) = c - a by omega] at h
    exact h.symm
  unfold chain
  rw [hsplit, List.foldlM_append]
  rfl

/-- One more chain step: step `stop` applies F with type 0 and words (leaf, index, stop). -/
theorem chain_succ (X : Node) {start stop : Nat} (h : start ≤ stop) :
    (chain H S p index X start (stop + 1)).run =
      (H.F S (p.chainStep index stop) (chain H S p index X start stop).run).run := by
  rw [← chain_chain H S p index X h (Nat.le_succ stop)]
  simp [chain]

end Chain

/-! ## Bits -/

section Bits

/-- A bit is 0 or 1. -/
theorem bit_lt_two (data : Bytes) (i : Nat) : bit data i < 2 := Nat.mod_lt _ (by decide)

/-- Reading no bits gives 0. -/
theorem bits_zero (data : Bytes) (start : Nat) : bits data start 0 = 0 := rfl

/-- Reading one more bit doubles the value and adds the bit. -/
theorem bits_succ (data : Bytes) (start count : Nat) :
    bits data start (count + 1) = 2 * bits data start count + bit data (start + count) := by
  simp [bits, List.range_succ, List.foldl_append]

/-- `count` bits give a number below `2^count`. -/
theorem bits_lt (data : Bytes) (start count : Nat) : bits data start count < 2 ^ count := by
  induction count with
  | zero => simp [bits_zero]
  | succ count ih =>
    have := bit_lt_two data (start + count)
    rw [bits_succ, Nat.pow_succ]
    omega

/-- Reading `a + b` bits is reading `a` bits and then `b` bits. -/
theorem bits_add (data : Bytes) (start a b : Nat) :
    bits data start (a + b) = bits data start a * 2 ^ b + bits data (start + a) b := by
  induction b with
  | zero => simp [bits_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, bits_succ, bits_succ, ih, Nat.pow_succ, Nat.add_assoc start a b]
    have e : bits data start a * (2 ^ b * 2) = 2 * (bits data start a * 2 ^ b) := by
      rw [Nat.mul_comm (2 ^ b) 2, Nat.mul_left_comm]
    rw [e]
    omega

/-- The eight bits of byte `k` are the byte. -/
theorem bits_byte (data : Bytes) (k : Nat) : bits data (8 * k) 8 = (data.getD k 0).toNat := by
  have hlt := (data.getD k 0).toNat_lt
  have e : ∀ j, j < 8 → (8 * k + j) / 8 = k ∧ (8 * k + j) % 8 = j := by intro j hj; omega
  show bits data (8 * k) (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = _
  simp only [bits_succ, bits_zero, bit, e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, Nat.reduceLT,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow]
  generalize (data.getD k 0).toNat = b at hlt ⊢
  have h1 := Nat.div_add_mod b 2
  have h2 := Nat.div_add_mod (b / 2) 2
  have h3 := Nat.div_add_mod (b / 4) 2
  have h4 := Nat.div_add_mod (b / 8) 2
  have h5 := Nat.div_add_mod (b / 16) 2
  have h6 := Nat.div_add_mod (b / 32) 2
  have h7 := Nat.div_add_mod (b / 64) 2
  have h8 := Nat.div_add_mod (b / 128) 2
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul] at h1 h2 h3 h4 h5 h6 h7 h8
  have h9 : b / 256 = 0 := by omega
  rw [h9] at h8
  omega

/-- A digit is at most 7: three bits. -/
theorem digit_lt (G : Node) (i : Nat) : digit G i < 8 := bits_lt _ _ 3

/-- Entry `i` of `digits` is `digit i`. -/
theorem getElem_digits (G : Node) (i : Nat) (h : i < 53) : (digits G)[i] = digit G i := by
  simp [digits]

/-- Entry `i` of `digits` is `digit i`, for an index in `Fin 53`. -/
theorem getElem_digits_fin (G : Node) (i : Fin 53) : (digits G)[i] = digit G i :=
  getElem_digits G i i.isLt

/-- Each FORS index is below `2^10`: it selects a leaf of its FORS tree. -/
theorem getElem_forsIndices_lt (D : Vector UInt8 64) (t : Nat) (h : t < 18) :
    (forsIndices D)[t] < 2 ^ forsHeight := by
  simp only [forsIndices, Vector.getElem_ofFn]
  exact bits_lt _ _ _

end Bits

/-! ## Positions -/

section Positions

/-- A statement about the three layers is its three instances. -/
theorem forall_fin3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

/-- The layer of `position layer J` is `layer`. -/
@[simp] theorem position_layer (layer : Fin 3) (J : UInt32) : (position layer J).layer = layer :=
  rfl

/-- The leaf of a position is the index modulo `2^h`, as a number. -/
theorem position_leaf_toNat (layer : Fin 3) (J : UInt32) :
    (position layer J).leaf.toNat = J.toNat % 2 ^ height layer := by
  revert layer
  exact forall_fin3.mpr ⟨rfl, rfl, rfl⟩

/-- The tree of a position is the index divided by `2^h`, as a number. -/
theorem position_tree_toNat (layer : Fin 3) (J : UInt32) :
    (position layer J).tree.toNat = J.toNat / 2 ^ height layer := by
  revert layer
  exact forall_fin3.mpr
    ⟨Nat.shiftRight_eq_div_pow _ _, Nat.shiftRight_eq_div_pow _ _, Nat.shiftRight_eq_div_pow _ _⟩

/-- The leaf of a position is a leaf of a tree of its layer. -/
theorem position_leaf_lt (layer : Fin 3) (J : UInt32) :
    (position layer J).leaf.toNat < 2 ^ height layer := by
  rw [position_leaf_toNat]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A position determines its index: the tree shifted left by the height of the layer, joined
with the leaf. This is the tree number, in the layer below, of the tree below the position. -/
theorem position_tree_shiftLeft_or_leaf (layer : Fin 3) (J : UInt32) :
    (position layer J).tree <<< (height layer).toUInt32 ||| (position layer J).leaf = J := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, position_leaf_toNat, position_tree_toNat]
  have hJ := J.toNat_lt
  revert layer
  refine forall_fin3.mpr ⟨?_, ?_, ?_⟩
  · show (J.toNat / 2 ^ 8) <<< 8 % 2 ^ 32 ||| J.toNat % 2 ^ 8 = J.toNat
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
    omega
  · show (J.toNat / 2 ^ 8) <<< 8 % 2 ^ 32 ||| J.toNat % 2 ^ 8 = J.toNat
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
    omega
  · show (J.toNat / 2 ^ 16) <<< 16 % 2 ^ 32 ||| J.toNat % 2 ^ 16 = J.toNat
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
    omega

/-- The position at each layer on the path of the index `J`: layer 0 splits `J`, and each layer
above splits the tree number of the layer below. `signDetail` and `verifySignature` visit these
three positions. -/
def pathPosition (J : UInt32) : Fin 3 → Position
  | 0 => position 0 J
  | 1 => position 1 (position 0 J).tree
  | 2 => position 2 (position 1 (position 0 J).tree).tree

/-- The layer of the position at layer `layer` on a path is `layer`. -/
@[simp] theorem pathPosition_layer (J : UInt32) (layer : Fin 3) :
    (pathPosition J layer).layer = layer := by
  revert layer
  exact forall_fin3.mpr ⟨rfl, rfl, rfl⟩

/-- Each position on a path has its leaf in range for its layer. -/
theorem pathPosition_leaf_lt (J : UInt32) (layer : Fin 3) :
    (pathPosition J layer).leaf.toNat < 2 ^ height layer := by
  revert layer
  exact forall_fin3.mpr ⟨position_leaf_lt 0 _, position_leaf_lt 1 _, position_leaf_lt 2 _⟩

/-- The leaf at layer 0 is bits 0 to 7 of `J`. -/
theorem pathPosition_zero_leaf_toNat (J : UInt32) :
    (pathPosition J 0).leaf.toNat = J.toNat % 2 ^ 8 := position_leaf_toNat 0 J

/-- The tree at layer 0 is bits 8 to 31 of `J`. -/
theorem pathPosition_zero_tree_toNat (J : UInt32) :
    (pathPosition J 0).tree.toNat = J.toNat / 2 ^ 8 := position_tree_toNat 0 J

/-- The leaf at layer 1 is bits 8 to 15 of `J`. -/
theorem pathPosition_one_leaf_toNat (J : UInt32) :
    (pathPosition J 1).leaf.toNat = J.toNat / 2 ^ 8 % 2 ^ 8 := by
  show (position 1 _).leaf.toNat = _
  rw [position_leaf_toNat, position_tree_toNat]

/-- The tree at layer 1 is bits 16 to 31 of `J`. -/
theorem pathPosition_one_tree_toNat (J : UInt32) :
    (pathPosition J 1).tree.toNat = J.toNat / 2 ^ 16 := by
  show (position 1 _).tree.toNat = _
  rw [position_tree_toNat, position_tree_toNat]
  show J.toNat / 2 ^ 8 / 2 ^ 8 = _
  omega

/-- The leaf at layer 2 is bits 16 to 31 of `J`. -/
theorem pathPosition_two_leaf_toNat (J : UInt32) :
    (pathPosition J 2).leaf.toNat = J.toNat / 2 ^ 16 := by
  have hJ := J.toNat_lt
  show (position 2 (pathPosition J 1).tree).leaf.toNat = _
  rw [position_leaf_toNat, pathPosition_one_tree_toNat]
  show J.toNat / 2 ^ 16 % 2 ^ 16 = _
  omega

/-- The tree number at layer 0 is below `2^24`. -/
theorem pathPosition_zero_tree_lt (J : UInt32) : (pathPosition J 0).tree.toNat < 2 ^ 24 := by
  have hJ := J.toNat_lt
  rw [pathPosition_zero_tree_toNat]
  omega

/-- The tree number at layer 1 is below `2^16`. -/
theorem pathPosition_one_tree_lt (J : UInt32) : (pathPosition J 1).tree.toNat < 2 ^ 16 := by
  have hJ := J.toNat_lt
  rw [pathPosition_one_tree_toNat]
  omega

/-- The top position of every path is in tree 0 of layer 2, the tree of `PK.root`. -/
theorem pathPosition_two_tree (J : UInt32) : (pathPosition J 2).tree = 0 := by
  have hJ := J.toNat_lt
  apply UInt32.toNat_inj.mp
  show (position 2 (pathPosition J 1).tree).tree.toNat = _
  rw [position_tree_toNat, pathPosition_one_tree_toNat]
  show J.toNat / 2 ^ 16 / 2 ^ 16 = 0
  omega

/-- The tree below the position at layer 1 is the tree of the position at layer 0. -/
theorem pathPosition_one_below (J : UInt32) :
    (pathPosition J 1).tree <<< (height 1).toUInt32 ||| (pathPosition J 1).leaf =
      (pathPosition J 0).tree :=
  position_tree_shiftLeft_or_leaf 1 _

/-- The tree below the position at layer 2 is the tree of the position at layer 1. -/
theorem pathPosition_two_below (J : UInt32) :
    (pathPosition J 2).tree <<< (height 2).toUInt32 ||| (pathPosition J 2).leaf =
      (pathPosition J 1).tree :=
  position_tree_shiftLeft_or_leaf 2 _

/-! ### Live positions -/

private theorem testBit_mask (i : Nat) :
    Nat.testBit 0xFE008080 i = (i = 7 ∨ i = 15 ∨ (25 ≤ i ∧ i < 32) : Bool) := by
  by_cases hi : i < 32
  · interval_cases i <;> rfl
  · have : Nat.testBit 0xFE008080 i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    rw [this]
    simp; omega

/-- The mask `0xFE008080` as arithmetic: the leaf index at each layer is in the slice that a
regular key builds. -/
theorem and_prunedMask_eq_zero_iff (n : Nat) :
    n &&& 0xFE008080 = 0 ↔
      n % 2 ^ 8 < 2 ^ 7 ∧ n / 2 ^ 8 % 2 ^ 8 < 2 ^ 7 ∧ n / 2 ^ 16 % 2 ^ 16 < 2 ^ 9 := by
  have key : n &&& 0xFE008080 = 0 ↔
      ∀ i, (i = 7 ∨ i = 15 ∨ (25 ≤ i ∧ i < 32)) → n / 2 ^ i % 2 = 0 := by
    constructor
    · intro h i hi
      have := congrArg (Nat.testBit · i) h
      simp only [Nat.testBit_and, testBit_mask, Nat.zero_testBit, hi, decide_true,
        Bool.and_true] at this
      rw [Nat.testBit_eq_decide_div_mod_eq] at this
      have h2 := Nat.mod_lt (n / 2 ^ i) (show 0 < 2 by decide)
      simp at this
      omega
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, testBit_mask, Nat.zero_testBit]
      by_cases hi : i = 7 ∨ i = 15 ∨ (25 ≤ i ∧ i < 32)
      · have := h i hi
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp [this]
      · simp [hi]
  rw [key]
  constructor
  · intro h
    have h7 := h 7 (by omega)
    have h15 := h 15 (by omega)
    have h25 := h 25 (by omega)
    have h26 := h 26 (by omega)
    have h27 := h 27 (by omega)
    have h28 := h 28 (by omega)
    have h29 := h 29 (by omega)
    have h30 := h 30 (by omega)
    have h31 := h 31 (by omega)
    omega
  · rintro ⟨h0, h1, h2⟩ i hi
    rcases hi with rfl | rfl | ⟨hlo, hhi⟩
    · omega
    · omega
    · interval_cases i <;> omega

/-- Pruning: `J & 0xFE008080 = 0` holds exactly when the leaf of `J` is in the live slice at every
layer. -/
theorem isLive_iff (J : UInt32) :
    isLive J = true ↔ ∀ layer, inLiveSlice layer (pathPosition J layer).leaf = true := by
  have hJ := J.toNat_lt
  have h1 : isLive J = true ↔ J.toNat &&& 0xFE008080 = 0 := by
    simp [isLive, prunedPositionBits, ← UInt32.toNat_inj, UInt32.toNat_and]
  have h2 : J.toNat / 2 ^ 16 % 2 ^ 16 = J.toNat / 2 ^ 16 := by omega
  rw [h1, and_prunedMask_eq_zero_iff, forall_fin3, h2]
  simp only [inLiveSlice, pathPosition_zero_leaf_toNat, pathPosition_one_leaf_toNat,
    pathPosition_two_leaf_toNat, decide_eq_true_eq]

/-- An accepted position has, at every layer, its leaf in the subtree that the key builds: every
leaf for a custody key, and the live slice for a regular key. -/
theorem acceptsPosition_leaf_lt (mode : Mode) (J : UInt32) (h : acceptsPosition mode J = true)
    (layer : Fin 3) : (pathPosition J layer).leaf.toNat < 2 ^ builtHeight mode layer := by
  cases mode with
  | custody => exact pathPosition_leaf_lt J layer
  | regular =>
    have := (isLive_iff J).mp h layer
    simpa [inLiveSlice, builtHeight] using this

end Positions

/-! ## Signer components -/

section Signer

variable (H : Hashes Id)

/-! ### One-time keys and trees -/

/-- The one-time public key at `p` is T of the 53 chain ends. -/
theorem otsLeaf_run (k : Seeds) (p : Position) :
    (otsLeaf H k p).run =
      (otsPublicKey H k.S p
        (Vector.ofFn fun i : Fin 53 => (otsChainValue H k p i chainSteps).run)).run := by
  unfold otsLeaf
  rw [Id.run_bind, Vector.idRun_ofFnM]

/-- The value at step `step` of a chain of a one-time key is its secret advanced from step 0. -/
theorem otsChainValue_run (k : Seeds) (p : Position) (index step : Nat) :
    (otsChainValue H k p index step).run =
      (chain H k.S p index (otsSecret H k p index).run 0 step).run := rfl

/-- The leaf of the tree of `p` with index `i` is the one-time public key at that leaf. -/
def xmssLeaf (k : Seeds) (p : Position) (i : Nat) : Id Node :=
  otsLeaf H k { p with leaf := i.toUInt32 }

/-- `xmssTree` is `prunedSubtree` with the one-time public keys as leaves, H at type 2 as parent
and the derived siblings above the built height. -/
theorem xmssTree_run (k : Seeds) (p : Position) :
    (xmssTree H k p).run =
      (prunedSubtree (xmssLeaf H k p) (treeParent H k.S p) (derivedSibling H k.S k.skPrf p)
        (builtHeight k.mode p.layer) p.leaf.toNat (height p.layer)).run := rfl

/-- The root of the tree of `p`, as a pure node: it depends on the layer and the tree of `p`
only. -/
theorem xmssTree_fst (k : Seeds) (p : Position) :
    (xmssTree H k p).run.1 = (xmssRoot H k p.layer p.tree).run :=
  prunedSubtree_fst_congr _ _ _ _ _ _ _

/-- `xmssRoot` is the root that `xmssTree` returns for leaf 0. -/
theorem xmssRoot_run (k : Seeds) (layer : Fin 3) (tree : UInt32) :
    (xmssRoot H k layer tree).run = (xmssTree H k { layer, tree, leaf := 0 }).run.1 := rfl

/-- The authentication path that `xmssTree` returns for a built leaf folds, from the one-time
public key at `p`, to the root that it returns. -/
theorem foldPath_xmssTree (k : Seeds) (p : Position) (hleaf : p.leaf.toNat < 2 ^ height p.layer)
    (hbuilt : p.leaf.toNat < 2 ^ builtHeight k.mode p.layer) :
    (foldPath (treeParent H k.S p) 0 p.leaf.toNat (otsLeaf H k p).run
      (xmssTree H k p).run.2.toList).run = (xmssTree H k p).run.1 := by
  have h := foldPath_prunedSubtree (xmssLeaf H k p) (treeParent H k.S p)
    (derivedSibling H k.S k.skPrf p) (builtHeight k.mode p.layer) p.leaf.toNat (height p.layer)
    hleaf hbuilt
  have hl : (xmssLeaf H k p p.leaf.toNat).run = (otsLeaf H k p).run := by
    simp [xmssLeaf]
  rw [hl] at h
  rw [xmssTree_run, prunedSubtree_fst]
  exact h

/-! ### One-time signatures -/

/-- An attempt gives the digits of the digit hash if the digit hash qualifies. -/
theorem otsAttempt_run (S : Node) (p : Position) (V : Node) (c : UInt32) :
    (otsAttempt H S p V c).run =
      if qualifies (digitHash H S p V c).run then some (digits (digitHash H S p V c).run)
      else none := rfl

/-- `otsSign` returns the counter of `otsCounter` and each chain secret advanced by its digit. -/
theorem otsSign_eq_some (k : Seeds) (p : Position) (V : Node) (c : UInt32)
    (values : Vector Node 53) :
    (otsSign H k p V).run = some (c, values) ↔
      ∃ ds : Vector Nat 53, (otsCounter H k.S p V).run = some (c, ds) ∧
        values = Vector.ofFn fun i : Fin 53 => (otsChainValue H k p i ds[i]).run := by
  unfold otsSign
  rw [Id.run_bind]
  cases hc : (otsCounter H k.S p V).run with
  | none => simp
  | some r =>
    obtain ⟨c', ds⟩ := r
    simp only [Id.run_bind, Id.run_pure, Vector.idRun_ofFnM, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨ds, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨ds', ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

/-- `otsSign` is exhausted exactly when `otsCounter` is. -/
theorem otsSign_eq_none (k : Seeds) (p : Position) (V : Node) :
    (otsSign H k p V).run = none ↔ (otsCounter H k.S p V).run = none := by
  unfold otsSign
  rw [Id.run_bind]
  cases hc : (otsCounter H k.S p V).run with
  | none => simp
  | some r =>
    obtain ⟨c', ds⟩ := r
    simp

/-- `xmssSign` returns the one-time signature of `otsSign` with the path and the root of
`xmssTree`. -/
theorem xmssSign_eq_some (k : Seeds) (p : Position) (V : Node) (sig : XmssSig (height p.layer))
    (root : Node) :
    (xmssSign H k p V).run = some (sig, root) ↔
      (otsSign H k p V).run = some (sig.counter, sig.chains) ∧
        sig.path = (xmssTree H k p).run.2 ∧ root = (xmssTree H k p).run.1 := by
  unfold xmssSign
  rw [Id.run_bind]
  cases hc : (otsSign H k p V).run with
  | none => simp
  | some r =>
    obtain ⟨c, values⟩ := r
    obtain ⟨c', values', path'⟩ := sig
    simp only [Id.run_bind, Id.run_pure, Option.some.injEq, Prod.mk.injEq, XmssSig.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

/-! ### FORS -/

/-- The leaf with absolute index `x` of the FORS instance at `p`: F of its secret. -/
def forsLeafNode (k : Seeds) (p : Position) (x : Nat) : Id Node :=
  forsLeaf H k.S p x (forsSecret H k p x).run

/-- `forsTree` is `subtree` of height 10 at index `t`, with the FORS leaves and H at type 3. -/
theorem forsTree_run (k : Seeds) (p : Position) (t index : Nat) :
    (forsTree H k p t index).run =
      (subtree (forsLeafNode H k p) (forsParent H k.S p) index forsHeight t).run := rfl

/-- The root of a FORS tree does not depend on the opened leaf. -/
theorem forsTree_fst_congr (k : Seeds) (p : Position) (t index index' : Nat) :
    (forsTree H k p t index).run.1 = (forsTree H k p t index').run.1 :=
  subtree_fst_congr _ _ _ _ _ _

/-- `forsSign` returns T of the eighteen roots, and for each tree `t` the secret at absolute index
`1024·t + indices[t]` with its ten siblings. -/
theorem forsSign_run (k : Seeds) (p : Position) (indices : Vector Nat 18) :
    (forsSign H k p indices).run =
      ((forsPublicKey H k.S p
          (Vector.ofFn fun t : Fin 18 => (forsTree H k p t indices[t]).run.1)).run,
        Vector.ofFn fun t : Fin 18 =>
          ({ secret := (forsSecret H k p (2 ^ forsHeight * t + indices[t])).run
             path := (forsTree H k p t indices[t]).run.2 } : ForsProof)) := by
  unfold forsSign
  generalize forsTree H k p = tree
  rw [Id.run_bind, Vector.idRun_ofFnM]
  simp only [Id.run_bind, Id.run_pure, Vector.map_ofFn]
  rfl

/-- The FORS public key that `forsSign` returns is T of the eighteen roots. -/
theorem forsSign_fst (k : Seeds) (p : Position) (indices : Vector Nat 18) :
    (forsSign H k p indices).run.1 =
      (forsPublicKey H k.S p
        (Vector.ofFn fun t : Fin 18 => (forsTree H k p t indices[t]).run.1)).run := by
  rw [forsSign_run]

/-- Proof `t` of `forsSign`: the secret at absolute index `1024·t + indices[t]` and its ten
siblings. -/
theorem forsSign_snd_getElem (k : Seeds) (p : Position) (indices : Vector Nat 18) (t : Nat)
    (ht : t < 18) :
    (forsSign H k p indices).run.2[t] =
      { secret := (forsSecret H k p (2 ^ forsHeight * t + indices[t])).run
        path := (forsTree H k p t indices[t]).run.2 } := by
  rw [forsSign_run, Vector.getElem_ofFn]
  rfl

/-- The FORS public key that `forsSign` returns does not depend on the opened indices. -/
theorem forsSign_fst_congr (k : Seeds) (p : Position) (indices indices' : Vector Nat 18) :
    (forsSign H k p indices).run.1 = (forsSign H k p indices').run.1 := by
  rw [forsSign_fst, forsSign_fst]
  have h : (Vector.ofFn fun t : Fin 18 => (forsTree H k p t indices[t]).run.1) =
      Vector.ofFn fun t : Fin 18 => (forsTree H k p t indices'[t]).run.1 := by
    apply Vector.ext
    intro t ht
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    exact forsTree_fst_congr H k p t _ _
  rw [h]

/-! ### The randomizer -/

/-- The accepted randomizer is the candidate of its counter, its digest is the message digest
under it, and the key accepts the position of the digest. -/
theorem findRandomizer_eq_some (sk : SecretKey) (M : Bytes) (c : UInt32) (R : Node)
    (D : Vector UInt8 64) (h : (findRandomizer H sk M).run = some (c, R, D)) :
    R = (H.randomizer sk.skPrf sk.S M c).run ∧ D = (messageDigest H R sk.publicKey M).run ∧
      acceptsPosition sk.mode (positionJ D) = true := by
  have h1 := ((smallestCounter_eq_some _ c (R, D)).mp h).1
  unfold randomizerCandidate at h1
  simp only [Id.run_bind, Id.run_pure] at h1
  split at h1
  · rename_i hacc
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨rfl, rfl, hacc⟩
  · cases h1

/-! ### Signing -/

/-- The components of an honest signature: the accepted randomizer and its digest `D`, the FORS
signature at the position of `D`, and one XMSS signature per layer along the path of positions,
each signing the root that the layer below returned. -/
theorem signDetail_eq_some (sk : SecretKey) (M : Bytes) (d : SignDetail)
    (h : (signDetail H sk M).run = some d) :
    ∃ D : Vector UInt8 64,
      (findRandomizer H sk M).run = some (d.randomizerCounter, d.signature.R, D) ∧
      d.J = positionJ D ∧ d.forsIndices = forsIndices D ∧
      (forsSign H sk.toSeeds (pathPosition d.J 0) d.forsIndices).run =
        (d.forsPublicKey, d.signature.fors) ∧
      (xmssSign H sk.toSeeds (pathPosition d.J 0) d.forsPublicKey).run =
        some (d.signature.layer0, d.layerRoots[0]) ∧
      (xmssSign H sk.toSeeds (pathPosition d.J 1) d.layerRoots[0]).run =
        some (d.signature.layer1, d.layerRoots[1]) ∧
      (xmssSign H sk.toSeeds (pathPosition d.J 2) d.layerRoots[1]).run =
        some (d.signature.layer2, d.layerRoots[2]) := by
  unfold signDetail at h
  simp only [bind, pure, Id.run] at h
  split at h
  · rename_i rc R D hfr
    split at h
    rename_i V0 fors hfs
    split at h
    · rename_i layer0 V1 h0
      split at h
      · rename_i layer1 V2 h1
        split at h
        · rename_i layer2 V3 h2
          cases h
          exact ⟨D, hfr, rfl, rfl, hfs, h0, h1, h2⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The converse of `signDetail_eq_some`: the components determine the result of `signDetail`. -/
theorem signDetail_of_components (sk : SecretKey) (M : Bytes) (d : SignDetail)
    (D : Vector UInt8 64)
    (hfr : (findRandomizer H sk M).run = some (d.randomizerCounter, d.signature.R, D))
    (hJ : d.J = positionJ D) (hfi : d.forsIndices = forsIndices D)
    (hfs : (forsSign H sk.toSeeds (pathPosition d.J 0) d.forsIndices).run =
      (d.forsPublicKey, d.signature.fors))
    (h0 : (xmssSign H sk.toSeeds (pathPosition d.J 0) d.forsPublicKey).run =
      some (d.signature.layer0, d.layerRoots[0]))
    (h1 : (xmssSign H sk.toSeeds (pathPosition d.J 1) d.layerRoots[0]).run =
      some (d.signature.layer1, d.layerRoots[1]))
    (h2 : (xmssSign H sk.toSeeds (pathPosition d.J 2) d.layerRoots[1]).run =
      some (d.signature.layer2, d.layerRoots[2])) :
    (signDetail H sk M).run = some d := by
  obtain ⟨rc, fi, J, fpk, roots, ⟨R, fors, l0, l1, l2⟩⟩ := d
  dsimp only at hfr hJ hfi hfs h0 h1 h2
  subst hJ hfi
  have hfr' : findRandomizer H sk M = some (rc, R, D) := hfr
  have hfs' : forsSign H sk.toSeeds (position 0 (positionJ D)) (forsIndices D) = (fpk, fors) := hfs
  have h0' : xmssSign H sk.toSeeds (position 0 (positionJ D)) fpk = some (l0, roots[0]) := h0
  have h1' : xmssSign H sk.toSeeds (position 1 (position 0 (positionJ D)).tree) roots[0] =
      some (l1, roots[1]) := h1
  have h2' : xmssSign H sk.toSeeds (position 2 (position 1 (position 0 (positionJ D)).tree).tree)
      roots[1] = some (l2, roots[2]) := h2
  have hroots : #v[roots[0], roots[1], roots[2]] = roots := by
    apply Vector.ext
    intro i hi
    interval_cases i <;> rfl
  unfold signDetail
  simp only [bind, pure, Id.run, hfr', hfs', h0', h1', h2', hroots]

/-- `sign` is the signature of `signDetail`. -/
theorem sign_eq_some (sk : SecretKey) (M : Bytes) (sig : Signature) :
    (sign H sk M).run = some sig ↔
      ∃ d : SignDetail, (signDetail H sk M).run = some d ∧ d.signature = sig :=
  Option.map_eq_some_iff

end Signer

/-! ## Verifier components -/

section Verifier

variable (H : Hashes Id)

/-- The root of a FORS tree that the verifier recovers from a proof. -/
theorem forsRootFromProof_run (S : Node) (p : Position) (t index : Nat) (proof : ForsProof) :
    (forsRootFromProof H S p t index proof).run =
      (foldPath (forsParent H S p) 0 (2 ^ forsHeight * t + index)
        (forsLeaf H S p (2 ^ forsHeight * t + index) proof.secret).run proof.path.toList).run :=
  rfl

/-- The FORS public key that the verifier recovers: T of the eighteen recovered roots. -/
theorem forsPublicKeyFromSig_run (S : Node) (p : Position) (indices : Vector Nat 18)
    (proofs : Vector ForsProof 18) :
    (forsPublicKeyFromSig H S p indices proofs).run =
      (forsPublicKey H S p (Vector.ofFn fun t : Fin 18 =>
        (forsRootFromProof H S p t indices[t] proofs[t]).run)).run := by
  unfold forsPublicKeyFromSig
  rw [Id.run_bind, Vector.idRun_ofFnM]

/-- The one-time public key that the verifier recovers: if the digit hash qualifies, T of the 53
chain values each advanced from its digit to step 7. -/
theorem otsPublicKeyFromSig_run (S : Node) (p : Position) (V : Node) (counter : UInt32)
    (values : Vector Node 53) :
    (otsPublicKeyFromSig H S p V counter values).run =
      if qualifies (digitHash H S p V counter).run then
        some (otsPublicKey H S p (Vector.ofFn fun i : Fin 53 =>
          (chain H S p i values[i] (digit (digitHash H S p V counter).run i) chainSteps).run)).run
      else none := by
  unfold otsPublicKeyFromSig
  rw [Id.run_bind]
  by_cases hq : qualifies (digitHash H S p V counter).run = true
  · simp only [hq, ite_true]
    rw [Id.run_bind, Vector.idRun_ofFnM]
    rfl
  · simp only [hq]
    rfl

/-- The root that the verifier recovers from one layer: the path folded from the recovered
one-time public key. -/
theorem xmssRootFromSig_run (S : Node) (p : Position) (V : Node)
    (layer : XmssSig (height p.layer)) :
    (xmssRootFromSig H S p V layer).run =
      (otsPublicKeyFromSig H S p V layer.counter layer.chains).run.map fun leaf =>
        (foldPath (treeParent H S p) 0 p.leaf.toNat leaf layer.path.toList).run := by
  unfold xmssRootFromSig
  rw [Id.run_bind]
  cases (otsPublicKeyFromSig H S p V layer.counter layer.chains).run <;> rfl

/-- `verifySignature` accepts exactly when the three layers recover roots along the path of
positions of the digest, each layer signing the root of the layer below, and the last root is
`PK.root`. -/
theorem verifySignature_eq_true_iff (pk : PublicKey) (M : Bytes) (sig : Signature) :
    (verifySignature H pk M sig).run = true ↔
      ∃ V1 V2 : Node,
        (xmssRootFromSig H pk.S (pathPosition (positionJ (messageDigest H sig.R pk M).run) 0)
          (forsPublicKeyFromSig H pk.S
            (pathPosition (positionJ (messageDigest H sig.R pk M).run) 0)
            (forsIndices (messageDigest H sig.R pk M).run) sig.fors).run sig.layer0).run =
          some V1 ∧
        (xmssRootFromSig H pk.S (pathPosition (positionJ (messageDigest H sig.R pk M).run) 1)
          V1 sig.layer1).run = some V2 ∧
        (xmssRootFromSig H pk.S (pathPosition (positionJ (messageDigest H sig.R pk M).run) 2)
          V2 sig.layer2).run = some pk.root := by
  unfold verifySignature
  simp only [bind, pure, Id.run]
  generalize messageDigest H sig.R pk M = D
  split
  · rename_i V1 h0
    split
    · rename_i V2 h1
      split
      · rename_i V3 h2
        constructor
        · intro h
          have h3 : V3 = pk.root := by simpa using h
          exact ⟨V1, V2, h0, h1, h3 ▸ h2⟩
        · rintro ⟨V1', V2', h0', h1', h2'⟩
          obtain rfl : V1 = V1' := Option.some.inj (h0.symm.trans h0')
          obtain rfl : V2 = V2' := Option.some.inj (h1.symm.trans h1')
          obtain rfl : V3 = pk.root := Option.some.inj (h2.symm.trans h2')
          simp
      · rename_i hne
        constructor
        · intro h; cases h
        · rintro ⟨V1', V2', h0', h1', h2'⟩
          obtain rfl : V1 = V1' := Option.some.inj (h0.symm.trans h0')
          obtain rfl : V2 = V2' := Option.some.inj (h1.symm.trans h1')
          exact absurd h2' (hne _)
    · rename_i hne
      constructor
      · intro h; cases h
      · rintro ⟨V1', V2', h0', h1', h2'⟩
        obtain rfl : V1 = V1' := Option.some.inj (h0.symm.trans h0')
        exact absurd h1' (hne _)
  · rename_i hne
    constructor
    · intro h; cases h
    · rintro ⟨V1', V2', h0', h1', h2'⟩
      exact absurd h0' (hne _)

end Verifier

/-! ## Codec -/

section Codec

/-- The bytes `chunk` occur in `data` at byte offset `offset`. -/
def ReadsAt (data : Bytes) (offset : Nat) (chunk : Bytes) : Prop :=
  ∀ i, i < chunk.size → data[offset + i]? = chunk[i]?

/-- A byte string occurs in itself at offset 0. -/
theorem readsAt_self (chunk : Bytes) : ReadsAt chunk 0 chunk := by
  intro i _
  rw [Nat.zero_add]

/-- A chunk of `a` occurs in `a ++ b` at the same offset. -/
theorem ReadsAt.append_left {a : Bytes} {offset : Nat} {chunk : Bytes} (h : ReadsAt a offset chunk)
    (b : Bytes) : ReadsAt (a ++ b) offset chunk := by
  intro i hi
  have h1 := h i hi
  have h2 : offset + i < a.size := by
    by_contra hge
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge), Array.getElem?_eq_getElem hi] at h1
    cases h1
  rw [Array.getElem?_append_left h2, h1]

/-- A chunk of `b` occurs in `a ++ b` at its offset plus the size of `a`. -/
theorem ReadsAt.append_right {b : Bytes} {offset : Nat} {chunk : Bytes}
    (h : ReadsAt b offset chunk) (a : Bytes) : ReadsAt (a ++ b) (a.size + offset) chunk := by
  intro i hi
  have e : a.size + offset + i - a.size = offset + i := by omega
  rw [Array.getElem?_append_right (by omega), e, h i hi]

/-- A chunk of a chunk: offsets add. -/
theorem ReadsAt.trans {data : Bytes} {o₁ o₂ o : Nat} {c₁ c₂ : Bytes} (h₁ : ReadsAt data o₁ c₁)
    (h₂ : ReadsAt c₁ o₂ c₂) (ho : o = o₁ + o₂) : ReadsAt data o c₂ := by
  subst ho
  intro i hi
  have h3 := h₂ i hi
  have h4 : o₂ + i < c₁.size := by
    by_contra hge
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge), Array.getElem?_eq_getElem hi] at h3
    cases h3
  rw [Nat.add_assoc, h₁ (o₂ + i) h4, h3]

private theorem list_getElem?_flatMap {α β : Type} (f : α → List β) (n : Nat)
    (hf : ∀ a, (f a).length = n) (l : List α) (j i : Nat) (hj : j < l.length) (hi : i < n) :
    (l.flatMap f)[n * j + i]? = (f l[j])[i]? := by
  induction l generalizing j with
  | nil => cases hj
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; exact hi)]
      rfl
    | succ j =>
      have e : n * (j + 1) + i - (f a).length = n * j + i := by
        rw [hf, Nat.mul_succ]; omega
      rw [List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega), e,
        ih j (Nat.lt_of_succ_lt_succ hj)]
      rfl

private theorem list_length_flatMap {α β : Type} (f : α → List β) (n : Nat)
    (hf : ∀ a, (f a).length = n) (l : List α) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

/-- The size of a concatenation of chunks of `n` bytes. -/
theorem size_flatMap_uniform {α : Type} (f : α → Bytes) (n : Nat) (hf : ∀ a, (f a).size = n)
    (xs : Array α) : (xs.flatMap f).size = n * xs.size := by
  rw [← Array.length_toList, Array.toList_flatMap,
    list_length_flatMap (fun a => (f a).toList) n (fun a => by simpa using hf a)]
  simp

/-- In a concatenation of chunks of `n` bytes, chunk `j` is at offset `n · j`. -/
theorem readsAt_flatMap {α : Type} (f : α → Bytes) (n : Nat) (hf : ∀ a, (f a).size = n)
    (xs : Array α) (j : Nat) (hj : j < xs.size) : ReadsAt (xs.flatMap f) (n * j) (f xs[j]) := by
  intro i hi
  rw [hf] at hi
  rw [← Array.getElem?_toList, Array.toList_flatMap,
    list_getElem?_flatMap (fun a => (f a).toList) n (fun a => by simpa using hf a) xs.toList j i
      (by simpa using hj) hi]
  simp

/-! ### Reading nodes and words -/

/-- `nodeAt` reads a node that occurs at the offset. -/
theorem nodeAt_of_readsAt {data : Bytes} {offset : Nat} {v : Node}
    (h : ReadsAt data offset v.toArray) : nodeAt data offset = v := by
  apply Vector.ext
  intro i hi
  have h1 := h i (by simpa using hi)
  have h2 : v.toArray[i]? = some v[i] := by simp [hi]
  rw [h2] at h1
  simp only [nodeAt, Vector.getElem_ofFn, Array.getD_eq_getD_getElem?, h1, Option.getD_some]

private theorem be32_bytes (c : Nat) (hc : c < 2 ^ 32) :
    (((c / 2 ^ 24 % 2 ^ 8) * 2 ^ 8 + c / 2 ^ 16 % 2 ^ 8) * 2 ^ 8 + c / 2 ^ 8 % 2 ^ 8) * 2 ^ 8
      + c % 2 ^ 8 = c := by
  omega

/-- `be32At` reads a big-endian word that occurs at the offset. -/
theorem be32At_of_readsAt {data : Bytes} {offset : Nat} {c : UInt32}
    (h : ReadsAt data offset (be32 c)) : be32At data offset = c := by
  have hs : (be32 c).size = 4 := rfl
  have g : ∀ i (hi : i < (be32 c).size), data.getD (offset + i) 0 = (be32 c)[i] := by
    intro i hi
    have h1 := h i hi
    have h2 : (be32 c)[i]? = some (be32 c)[i] := Array.getElem?_eq_getElem hi
    rw [h2] at h1
    rw [Array.getD_eq_getD_getElem?, h1, Option.getD_some]
  have g0 := g 0 (by rw [hs]; decide)
  have g1 := g 1 (by rw [hs]; decide)
  have g2 := g 2 (by rw [hs]; decide)
  have g3 := g 3 (by rw [hs]; decide)
  have b0 := bits_byte data offset
  have b1 := bits_byte data (offset + 1)
  have b2 := bits_byte data (offset + 2)
  have b3 := bits_byte data (offset + 3)
  rw [Nat.add_zero] at g0
  rw [g0] at b0
  rw [g1] at b1
  rw [g2] at b2
  rw [g3] at b3
  have e : bits data (8 * offset) 32 =
      ((bits data (8 * offset) 8 * 2 ^ 8 + bits data (8 * (offset + 1)) 8) * 2 ^ 8
        + bits data (8 * (offset + 2)) 8) * 2 ^ 8 + bits data (8 * (offset + 3)) 8 := by
    rw [show (32 : Nat) = 8 + 8 + 8 + 8 from rfl, bits_add, bits_add, bits_add,
      show 8 * offset + 8 = 8 * (offset + 1) by omega,
      show 8 * offset + (8 + 8) = 8 * (offset + 2) by omega,
      show 8 * offset + (8 + 8 + 8) = 8 * (offset + 3) by omega]
  apply UInt32.toNat_inj.mp
  unfold be32At
  rw [e, b0, b1, b2, b3]
  have hc := c.toNat_lt
  have k := be32_bytes c.toNat hc
  simp only [be32, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt32.reduceToNat,
    Nat.reduceMod]
  rw [k]
  simp

/-! ### Sizes -/

/-- `be32` gives four bytes. -/
theorem size_be32 (c : UInt32) : (be32 c).size = 4 := rfl

/-- A concatenation of nodes has 20 bytes per node. -/
theorem size_concatNodes (nodes : Array Node) : (concatNodes nodes).size = 20 * nodes.size :=
  size_flatMap_uniform _ 20 (fun v => v.size_toArray) nodes

/-- A FORS proof is 220 bytes. -/
theorem ForsProof.size_encode (proof : ForsProof) : proof.encode.size = forsProofBytes := by
  simp [ForsProof.encode, size_concatNodes, forsProofBytes]

/-- A layer with trees of height `h` is `1,064 + 20·h` bytes. -/
theorem XmssSig.size_encode {h : Nat} (layer : XmssSig h) :
    layer.encode.size = otsBytes + 20 * h := by
  simp [XmssSig.encode, size_concatNodes, size_be32, otsBytes]
  omega

/-- A signature is 7,812 bytes. -/
theorem Signature.size_encode (sig : Signature) : sig.encode.size = signatureBytes := by
  simp [Signature.encode, XmssSig.size_encode, size_flatMap_uniform _ _ ForsProof.size_encode,
    otsBytes, forsProofBytes, signatureBytes, height]

/-- A public key is 40 bytes. -/
theorem PublicKey.size_encode (pk : PublicKey) : pk.encode.size = publicKeyBytes := by
  simp [PublicKey.encode, publicKeyBytes]

/-! ### The fields of the encodings -/

/-- Node `j` of a concatenation of nodes is at offset `20·j`. -/
theorem readsAt_concatNodes (nodes : Array Node) (j : Nat) (hj : j < nodes.size) :
    ReadsAt (concatNodes nodes) (20 * j) nodes[j].toArray :=
  readsAt_flatMap _ 20 (fun v => v.size_toArray) nodes j hj

/-- The secret of a FORS proof is at offset 0. -/
theorem ForsProof.readsAt_secret (proof : ForsProof) :
    ReadsAt proof.encode 0 proof.secret.toArray :=
  (readsAt_self _).append_left _

/-- Sibling `j` of a FORS proof is at offset `20 + 20·j`. -/
theorem ForsProof.readsAt_path (proof : ForsProof) (j : Nat) (hj : j < 10) :
    ReadsAt proof.encode (20 + 20 * j) proof.path[j].toArray := by
  have h := ((readsAt_self (concatNodes proof.path.toArray)).append_right
    proof.secret.toArray).trans (readsAt_concatNodes proof.path.toArray j (by simpa using hj)) rfl
  simpa [ForsProof.encode] using h

/-- The counter of a layer is at offset 0. -/
theorem XmssSig.readsAt_counter {h : Nat} (layer : XmssSig h) :
    ReadsAt layer.encode 0 (be32 layer.counter) :=
  ((readsAt_self _).append_left _).append_left _

/-- Chain value `i` of a layer is at offset `4 + 20·i`. -/
theorem XmssSig.readsAt_chains {h : Nat} (layer : XmssSig h) (i : Nat) (hi : i < 53) :
    ReadsAt layer.encode (4 + 20 * i) layer.chains[i].toArray := by
  have h := ((((readsAt_self (concatNodes layer.chains.toArray)).append_right
    (be32 layer.counter)).append_left (concatNodes layer.path.toArray)).trans
    (readsAt_concatNodes layer.chains.toArray i (by simpa using hi)) rfl)
  simpa [XmssSig.encode, size_be32] using h

/-- Sibling `j` of the path of a layer is at offset `1,064 + 20·j`. -/
theorem XmssSig.readsAt_path {h : Nat} (layer : XmssSig h) (j : Nat) (hj : j < h) :
    ReadsAt layer.encode (otsBytes + 20 * j) layer.path[j].toArray := by
  have h := ((readsAt_self (concatNodes layer.path.toArray)).append_right
    (be32 layer.counter ++ concatNodes layer.chains.toArray)).trans
    (readsAt_concatNodes layer.path.toArray j (by simpa using hj)) rfl
  simpa [XmssSig.encode, size_be32, size_concatNodes, otsBytes] using h

/-- The randomizer is at offset 0 of a signature. -/
theorem Signature.readsAt_R (sig : Signature) : ReadsAt sig.encode offsetR sig.R.toArray :=
  ((((readsAt_self _).append_left _).append_left _).append_left _).append_left _

/-- FORS proof `t` is at offset `20 + 220·t` of a signature. -/
theorem Signature.readsAt_fors (sig : Signature) (t : Nat) (ht : t < 18) :
    ReadsAt sig.encode (offsetFors + forsProofBytes * t) sig.fors[t].encode := by
  have h := (((((readsAt_self (sig.fors.toArray.flatMap ForsProof.encode)).append_right
    sig.R.toArray).append_left sig.layer0.encode).append_left sig.layer1.encode).append_left
    sig.layer2.encode).trans
    (readsAt_flatMap ForsProof.encode forsProofBytes ForsProof.size_encode sig.fors.toArray t
      (by simpa using ht)) rfl
  simpa [Signature.encode, offsetFors] using h

/-- Layer 0 is at offset 3,980 of a signature. -/
theorem Signature.readsAt_layer0 (sig : Signature) :
    ReadsAt sig.encode (offsetOts 0) sig.layer0.encode := by
  have h := (((readsAt_self sig.layer0.encode).append_right
    (sig.R.toArray ++ sig.fors.toArray.flatMap ForsProof.encode)).append_left
    sig.layer1.encode).append_left sig.layer2.encode
  simpa [Signature.encode, size_flatMap_uniform _ _ ForsProof.size_encode, forsProofBytes,
    offsetOts] using h

/-- Layer 1 is at offset 5,204 of a signature. -/
theorem Signature.readsAt_layer1 (sig : Signature) :
    ReadsAt sig.encode (offsetOts 1) sig.layer1.encode := by
  have h := ((readsAt_self sig.layer1.encode).append_right
    (sig.R.toArray ++ sig.fors.toArray.flatMap ForsProof.encode ++ sig.layer0.encode)).append_left
    sig.layer2.encode
  simpa [Signature.encode, size_flatMap_uniform _ _ ForsProof.size_encode, forsProofBytes,
    XmssSig.size_encode, otsBytes, height, offsetOts] using h

/-- Layer 2 is at offset 6,428 of a signature. -/
theorem Signature.readsAt_layer2 (sig : Signature) :
    ReadsAt sig.encode (offsetOts 2) sig.layer2.encode := by
  have h := (readsAt_self sig.layer2.encode).append_right
    (sig.R.toArray ++ sig.fors.toArray.flatMap ForsProof.encode ++ sig.layer0.encode
      ++ sig.layer1.encode)
  simpa [Signature.encode, size_flatMap_uniform _ _ ForsProof.size_encode, forsProofBytes,
    XmssSig.size_encode, otsBytes, height, offsetOts] using h

/-! ### Decoding an encoding -/

/-- `ForsProof.read` reads a FORS proof whose encoding occurs at the offset. -/
theorem ForsProof.read_eq {data : Bytes} {offset : Nat} {proof : ForsProof}
    (h : ReadsAt data offset proof.encode) : ForsProof.read data offset = proof := by
  obtain ⟨secret, path⟩ := proof
  simp only [ForsProof.read, ForsProof.mk.injEq]
  refine ⟨nodeAt_of_readsAt (h.trans (ForsProof.readsAt_secret _) rfl), ?_⟩
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  exact nodeAt_of_readsAt (h.trans (ForsProof.readsAt_path _ j hj)
    (by simp only [nodeBytes]; omega))

/-- In each layer the path follows the 1,064 bytes of the one-time signature. -/
theorem offsetPath_eq (layer : Fin 3) : offsetPath layer = offsetOts layer + otsBytes := by
  revert layer
  exact forall_fin3.mpr ⟨rfl, rfl, rfl⟩

/-- `XmssSig.read` reads a layer whose encoding occurs at the offset of the layer. -/
theorem XmssSig.read_eq {data : Bytes} {layer : Fin 3} {sig : XmssSig (height layer)}
    (h : ReadsAt data (offsetOts layer) sig.encode) : XmssSig.read data layer = sig := by
  obtain ⟨counter, chains, path⟩ := sig
  simp only [XmssSig.read, XmssSig.mk.injEq]
  refine ⟨be32At_of_readsAt (h.trans (XmssSig.readsAt_counter _) rfl), ?_, ?_⟩
  · apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    exact nodeAt_of_readsAt (h.trans (XmssSig.readsAt_chains _ i hi)
      (by simp only [nodeBytes, counterBytes]; omega))
  · apply Vector.ext
    intro j hj
    rw [Vector.getElem_ofFn]
    exact nodeAt_of_readsAt (h.trans (XmssSig.readsAt_path _ j hj)
      (by rw [offsetPath_eq]; simp only [nodeBytes]; omega))

/-- Decoding the encoding of a signature gives the signature. -/
theorem Signature.decode_encode (sig : Signature) : Signature.decode sig.encode = some sig := by
  have hfors : (Vector.ofFn fun t : Fin 18 =>
      ForsProof.read sig.encode (offsetFors + forsProofBytes * t)) = sig.fors := by
    apply Vector.ext
    intro t ht
    rw [Vector.getElem_ofFn]
    exact ForsProof.read_eq (Signature.readsAt_fors sig t ht)
  unfold Signature.decode
  rw [ite_eq_left (Signature.size_encode sig), nodeAt_of_readsAt (Signature.readsAt_R sig), hfors,
    XmssSig.read_eq (Signature.readsAt_layer0 sig), XmssSig.read_eq (Signature.readsAt_layer1 sig),
    XmssSig.read_eq (Signature.readsAt_layer2 sig)]

/-- Decoding the encoding of a public key gives the public key. -/
theorem PublicKey.decode_encode (pk : PublicKey) : PublicKey.decode pk.encode = some pk := by
  have hS : ReadsAt pk.encode 0 pk.S.toArray := (readsAt_self _).append_left _
  have hroot : ReadsAt pk.encode nodeBytes pk.root.toArray := by
    have h := (readsAt_self pk.root.toArray).append_right pk.S.toArray
    simpa [PublicKey.encode] using h
  unfold PublicKey.decode
  rw [ite_eq_left (PublicKey.size_encode pk), nodeAt_of_readsAt hS, nodeAt_of_readsAt hroot]

/-- `verify` on encodings is `verifySignature` on the decoded fields. -/
theorem verify_encode (H : Hashes Id) (pk : PublicKey) (M : Bytes) (sig : Signature) :
    (verify H pk.encode M sig.encode).run = (verifySignature H pk M sig).run := by
  unfold verify
  rw [PublicKey.decode_encode, Signature.decode_encode]

/-- `verify` accepts exactly the byte strings that decode to a public key and a signature that
`verifySignature` accepts. -/
theorem verify_eq_true_iff (H : Hashes Id) (pk M sig : Bytes) :
    (verify H pk M sig).run = true ↔
      ∃ (pk' : PublicKey) (sig' : Signature), PublicKey.decode pk = some pk' ∧
        Signature.decode sig = some sig' ∧ (verifySignature H pk' M sig').run = true := by
  unfold verify
  cases hpk : PublicKey.decode pk with
  | none => simp
  | some pk' =>
    cases hsig : Signature.decode sig with
    | none => simp
    | some sig' => simp

end Codec

end Bonsai.SpecLemmas
