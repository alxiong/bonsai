import Bonsai.Classify

/-!
# No honest call of H at the address of a derived sibling

For an arbitrary hash family `H : Hashes Id`, in both key modes. There is no oracle and no
probability.

Plan: `fv/plans/proof-direct.md` (hop G3 → G3.1, the preimage of a derived sibling);
`fv/plans/lemmas.md` (L3P); `fv/plans/roadblocks.md` (RB-L3P); spec section 4, item 3.

A derived sibling is the value at index 1 of a height `h` of a tree, from the built height and
below the height of the tree. The key takes it from SK.prf.

- `OffSibling mode S q`: the evaluation `q` is not a call of H under the public seed `S` at the
  tree-node address of a derived sibling.
- `offSibling_keyGen`, `offSibling_structureOn`, `offSibling_sign`: this holds for every
  evaluation of key generation, of the honest structure and of signing. The calls of H in a tree
  are at the nodes of the built slice, where index 1 occurs only below the built height, and at
  the leftmost nodes above it. `Bonsai.HonestCall` does not give this: its tree nodes are those of
  the full tree.
- `derivedSibling_of_structureAt`: the honest structure on the path of `J`, as a computation that
  can fail, succeeds only if every derived sibling of the three trees on the path does.

The auxiliary lemmas are in the namespace `Bonsai.SiblingCalls`.
-/

namespace Bonsai

open Surface.Spec

/-- The evaluation `q` is not a call of H under the public seed `S` at the address of a derived
sibling of a key of mode `mode`: height `h` from the built height and below the height of the
tree, index 1. For a custody key there are no such heights. -/
def OffSibling (mode : Mode) (S : Node) (q : Query) : Prop :=
  ∀ (p : Position) (h : ℕ) (L R : Node), builtHeight mode p.layer ≤ h → h < height p.layer →
    q.point ≠ (Call.H S (p.treeNode h 1) L R).point

namespace SiblingCalls

open Classify

variable {H : Hashes Id} {mode : Mode} {S : Node}

/-- The evaluation of a call of the key that is not a call of H. -/
theorem logs_call (c : Call) (hS : Enc.OfSeed S c) (hr : Enc.role c ≠ .H) :
    Logs (OffSibling mode S) (H.logging.query c.point) (fun _ => True) := by
  refine (logs_query H _ fun p h L R _ _ he => hr ?_).mono fun _ _ => trivial
  rw [Enc.point_injOn_ofSeed S hS (show Enc.OfSeed S (.H S (p.treeNode h 1) L R) from rfl) he]
  rfl

/-- A call of F. -/
theorem logs_F (A : Address) (X : Node) :
    Logs (OffSibling mode S) (H.logging.F S A X) (fun _ => True) :=
  logs_call (.F S A X) rfl nofun

/-- A call of T. -/
theorem logs_T (A : Address) (X : Array Node) :
    Logs (OffSibling mode S) (H.logging.T S A X) (fun _ => True) :=
  (logs_call (.T S A X) rfl nofun).map fun _ _ => trivial

/-- A digit hash. -/
theorem logs_G (A : Address) (V : Node) (c : UInt32) :
    Logs (OffSibling mode S) (H.logging.G S A V c) (fun _ => True) :=
  logs_call (.G S A V c) rfl nofun

/-- A derived sibling. -/
theorem logs_sibling (prf : Node) (A : Address) :
    Logs (OffSibling mode S) (H.logging.sibling prf S A) (fun _ => True) :=
  (logs_call (.sibling prf S A) rfl nofun).map fun _ _ => trivial

/-- A seed derivation. -/
theorem logs_seed (K : Vector UInt8 40) (mode' : Mode) (role : SeedRole)
    (hashP : Vector UInt8 64) :
    Logs (OffSibling mode S) (H.logging.seed K mode' role hashP) (fun _ => True) :=
  (logs_call (.seed K mode' role hashP) trivial nofun).map fun _ _ => trivial

/-- A call of H at an address that is not the address of a derived sibling. -/
theorem logs_H (A : Address) (L R : Node)
    (hA : ∀ (p : Position) (h : ℕ), builtHeight mode p.layer ≤ h → h < height p.layer →
      A ≠ p.treeNode h 1) :
    Logs (OffSibling mode S) (H.logging.H S A L R) (fun _ => True) := by
  refine (logs_query H _ fun p h L' R' hb hh he => hA p h hb hh ?_).mono fun _ _ => trivial
  have hc : Call.H S A L R = Call.H S (p.treeNode h 1) L' R' :=
    Enc.point_injOn_ofSeed S rfl rfl he
  injection hc

/-- A FORS parent. -/
theorem logs_forsParent (p : Position) (h i : ℕ) (L R : Node) :
    Logs (OffSibling mode S) (forsParent H.logging S p h i L R) (fun _ => True) :=
  logs_H _ _ _ fun _ _ _ _ he => absurd (address_eq he).2.2.1 (by decide)

/-- A parent of a tree, at a node of the built slice or at a leftmost node above it. -/
theorem logs_treeParent (p : Position) {h i : ℕ} (hh : h ≤ height p.layer)
    (hi : i < 2 ^ (builtHeight mode p.layer - h)) (L R : Node) :
    Logs (OffSibling mode S) (treeParent H.logging S p h i L R) (fun _ => True) := by
  refine logs_H _ _ _ fun p' h' hb hh' he => ?_
  have h16 : ∀ ℓ : Fin 3, height ℓ ≤ 16 := by decide
  obtain ⟨hl, -, -, -, h1, h2⟩ := address_eq he
  have b := h16 p.layer
  have b' := h16 p'.layer
  obtain rfl : h = h' := toUInt32_inj (by omega) (by omega) h1
  rw [← hl] at hb
  rw [Nat.sub_eq_zero_of_le hb, Nat.pow_zero] at hi
  obtain rfl : i = 0 := by omega
  exact absurd h2 (by decide)

/-- `subtree` at the node of height `h` and index `i`, below the node of height `top` and
index 0. -/
theorem logs_subtree {P : Query → Prop} {leaf : ℕ → StateT (Array Query) Id Node}
    {parent : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node} (x top : ℕ)
    (hleaf : ∀ i, Logs P (leaf i) (fun _ => True))
    (hparent : ∀ h i L R, h ≤ top → i < 2 ^ (top - h) → Logs P (parent h i L R) (fun _ => True)) :
    ∀ h i, h ≤ top → i < 2 ^ (top - h) → Logs P (subtree leaf parent x h i) (fun _ => True) := by
  intro h
  induction h with
  | zero => exact fun i _ _ => Logs.bind (hleaf i) fun _ _ => Logs.pure trivial
  | succ h ih =>
    intro i hh hi
    have hpow : 2 ^ (top - h) = 2 * 2 ^ (top - (h + 1)) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    unfold subtree
    refine Logs.bind (ih (2 * i) (by omega) (by omega)) fun _ _ => ?_
    refine Logs.bind (ih (2 * i + 1) (by omega) (by omega)) fun _ _ => ?_
    exact Logs.bind (hparent _ _ _ _ hh hi) fun _ _ => Logs.pure trivial

/-- `prunedSubtree` up to height `top`. -/
theorem logs_prunedSubtree {P : Query → Prop} {leaf : ℕ → StateT (Array Query) Id Node}
    {parent : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node}
    {sibling : ℕ → StateT (Array Query) Id Node} (built x top : ℕ) (hbt : built ≤ top)
    (hleaf : ∀ i, Logs P (leaf i) (fun _ => True))
    (hparent : ∀ h i L R, h ≤ top → i < 2 ^ (built - h) → Logs P (parent h i L R) (fun _ => True))
    (hsibling : ∀ h, Logs P (sibling h) (fun _ => True)) :
    ∀ h, h ≤ top → Logs P (prunedSubtree leaf parent sibling built x h) (fun _ => True) := by
  have hslice : ∀ h, h ≤ built → Logs P (subtree leaf parent x h 0) (fun _ => True) := fun h hh =>
    logs_subtree x built hleaf (fun h i L R hh hi => hparent h i L R (hh.trans hbt) hi) h 0 hh
      (Nat.two_pow_pos _)
  intro h
  induction h with
  | zero => exact fun _ => hslice 0 (Nat.zero_le _)
  | succ h ih =>
    intro hh
    unfold prunedSubtree
    split
    · rename_i hle
      exact hslice (h + 1) hle
    · refine Logs.bind (ih (by omega)) fun _ _ => ?_
      refine Logs.bind (hsibling h) fun _ _ => ?_
      exact Logs.bind (hparent _ _ _ _ hh (Nat.two_pow_pos _)) fun _ _ => Logs.pure trivial

section Signer

variable (k : Seeds)

/-- `otsChainValue` evaluates only F. -/
theorem logs_otsChainValue (p : Position) (i s : ℕ) :
    Logs (OffSibling mode k.S) (otsChainValue H.logging k p i s) (fun _ => True) := by
  unfold otsChainValue chain
  refine Logs.bind (logs_F _ _) fun X _ => ?_
  generalize List.range' 0 (s - 0) = l
  induction l generalizing X with
  | nil => exact Logs.pure trivial
  | cons s l ih =>
    rw [List.foldlM_cons]
    exact Logs.bind (logs_F _ _) fun Y _ => ih Y

/-- `otsLeaf` evaluates only F and T. -/
theorem logs_otsLeaf (p : Position) :
    Logs (OffSibling mode k.S) (otsLeaf H.logging k p) (fun _ => True) := by
  unfold Surface.Spec.otsLeaf
  exact Logs.bind (Logs.ofFnM fun i : Fin 53 => logs_otsChainValue k p i chainSteps) fun _ _ =>
    logs_T _ _

/-- `xmssTree` evaluates no H at the address of a derived sibling. -/
theorem logs_xmssTree (p : Position) :
    Logs (OffSibling k.mode k.S) (xmssTree H.logging k p) (fun _ => True) :=
  logs_prunedSubtree _ _ _ (builtHeight_le k.mode p.layer) (fun _ => logs_otsLeaf k _)
    (fun _ _ L R hh hi => logs_treeParent p hh hi L R) (fun _ => logs_sibling _ _) _ le_rfl

/-- `xmssRoot` evaluates no H at the address of a derived sibling. -/
theorem logs_xmssRoot (layer : Fin 3) (tree : UInt32) :
    Logs (OffSibling k.mode k.S) (xmssRoot H.logging k layer tree) (fun _ => True) :=
  (logs_xmssTree k _).map fun _ _ => trivial

/-- `subtree` with leaves and parents that all satisfy the predicate. -/
theorem logs_subtree_all {P : Query → Prop} {leaf : ℕ → StateT (Array Query) Id Node}
    {parent : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node} (x : ℕ)
    (hleaf : ∀ i, Logs P (leaf i) (fun _ => True))
    (hparent : ∀ h i L R, Logs P (parent h i L R) (fun _ => True)) (h i : ℕ) :
    Logs P (subtree leaf parent x h i) (fun _ => True) := by
  induction h generalizing i with
  | zero => exact Logs.bind (hleaf i) fun _ _ => Logs.pure trivial
  | succ h ih =>
    exact Logs.bind (ih _) fun _ _ => Logs.bind (ih _) fun _ _ =>
      Logs.bind (hparent _ _ _ _) fun _ _ => Logs.pure trivial

/-- `forsSign` evaluates H only at FORS addresses. -/
theorem logs_forsSign (p : Position) (indices : Vector ℕ 18) :
    Logs (OffSibling mode k.S) (forsSign H.logging k p indices) (fun _ => True) := by
  unfold forsSign
  refine Logs.bind (Logs.ofFnM (Q := fun _ _ => True) fun t : Fin 18 => ?_) fun _ _ =>
    Logs.bind (logs_T _ _) fun _ _ => Logs.pure trivial
  refine Logs.bind (logs_subtree_all _ (fun x => ?_) (logs_forsParent p) _ _) fun _ _ =>
    Logs.bind (logs_F _ _) fun _ _ => Logs.pure trivial
  exact Logs.bind (logs_F _ _) fun _ _ => logs_F _ _

/-- A counter search whose attempts all satisfy the predicate. -/
theorem logs_search {α : Type} {P : Query → Prop}
    {attempt : UInt32 → StateT (Array Query) Id (Option α)}
    (h : ∀ c, Logs P (attempt c) (fun _ => True)) :
    Logs P (smallestCounter attempt) (fun _ => True) :=
  (logs_searchFrom (Q := fun _ => True) (fun c => (h c).mono fun _ _ _ _ => trivial) _ _).mono
    fun _ _ => trivial

/-- `otsCounter` evaluates only the digit hash. -/
theorem logs_otsCounter (p : Position) (V : Node) :
    Logs (OffSibling mode S) (otsCounter H.logging S p V) (fun _ => True) :=
  logs_search fun _ => Logs.bind (logs_G _ _ _) fun _ _ => Logs.pure trivial

/-- `xmssSign` evaluates no H at the address of a derived sibling. -/
theorem logs_xmssSign (p : Position) (V : Node) :
    Logs (OffSibling k.mode k.S) (xmssSign H.logging k p V) (fun _ => True) := by
  unfold xmssSign otsSign
  refine Logs.bind (Q := fun _ => True) (Logs.bind (logs_otsCounter p V) ?_) ?_
  · rintro (_ | ⟨counter, d⟩) -
    · exact Logs.pure trivial
    · exact Logs.bind (Logs.ofFnM fun i : Fin 53 => logs_otsChainValue k p i d[i]) fun _ _ =>
        Logs.pure trivial
  · rintro (_ | ⟨counter, chains⟩) -
    · exact Logs.pure trivial
    · exact Logs.bind (logs_xmssTree k p) fun _ _ => Logs.pure trivial

/-- `signedNode` evaluates no H at the address of a derived sibling. -/
theorem logs_signedNode (p : Position) :
    Logs (OffSibling k.mode k.S) (signedNode H.logging k p) (fun _ => True) := by
  unfold signedNode
  split
  · exact (logs_forsSign k p _).map fun _ _ => trivial
  · exact logs_xmssRoot k _ _
  · exact logs_xmssRoot k _ _

/-- `structureAt` evaluates no H at the address of a derived sibling. -/
theorem logs_structureAt (J : UInt32) :
    Logs (OffSibling k.mode k.S) (structureAt H.logging k J) (fun _ => True) := by
  unfold structureAt
  refine Logs.bind (logs_forsSign k _ _) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree k _) fun _ _ => ?_
  refine Logs.bind (logs_signedNode k _) fun _ _ => ?_
  refine Logs.bind (logs_otsCounter _ _) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree k _) fun _ _ => ?_
  refine Logs.bind (logs_signedNode k _) fun _ _ => ?_
  refine Logs.bind (logs_otsCounter _ _) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree k _) fun _ _ => ?_
  refine Logs.bind (logs_signedNode k _) fun _ _ => ?_
  exact Logs.bind (logs_otsCounter _ _) fun _ _ => Logs.pure trivial

/-- `structureOn` evaluates no H at the address of a derived sibling. -/
theorem logs_structureOn (positions : List UInt32) :
    Logs (OffSibling k.mode k.S) (structureOn H.logging k positions) (fun _ => True) := by
  have key : ∀ {P : Query → Prop} {f : UInt32 → StateT (Array Query) Id Unit},
      (∀ J, Logs P (f J) (fun _ => True)) → Logs P (positions.forM f) (fun _ => True) := by
    intro P f hf
    induction positions with
    | nil => exact Logs.pure trivial
    | cons J rest ih => exact Logs.bind (hf J) fun _ _ => ih
  exact key (logs_structureAt k)

/-- `findRandomizer` evaluates no H. -/
theorem logs_findRandomizer (sk : SecretKey) (M : Bytes) :
    Logs (OffSibling mode sk.S) (findRandomizer H.logging sk M) (fun _ => True) := by
  refine logs_search fun c => ?_
  refine Logs.bind (Q := fun _ => True)
    ((logs_call (.randomizer sk.skPrf sk.S M c) rfl nofun).map fun _ _ => trivial) fun R _ => ?_
  refine Logs.bind (Q := fun _ => True) ?_ fun _ _ => Logs.pure trivial
  exact Logs.bind (logs_call (.I R sk.publicKey M) rfl nofun) fun d _ =>
    logs_call (.D R sk.S d) rfl nofun

/-- `sign` evaluates no H at the address of a derived sibling. -/
theorem logs_sign (sk : SecretKey) (M : Bytes) :
    Logs (OffSibling sk.mode sk.S) (sign H.logging sk M) (fun _ => True) := by
  unfold sign
  refine Logs.bind (Q := fun _ => True) ?_ fun _ _ => Logs.pure trivial
  unfold signDetail
  refine Logs.bind (logs_findRandomizer sk M) ?_
  rintro (_ | ⟨randomizerCounter, R, D⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_forsSign sk.toSeeds _ _) ?_
  rintro ⟨V0, fors⟩ -
  refine Logs.bind (logs_xmssSign sk.toSeeds _ _) ?_
  rintro (_ | ⟨layer0, V1⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_xmssSign sk.toSeeds _ _) ?_
  rintro (_ | ⟨layer1, V2⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_xmssSign sk.toSeeds _ _) ?_
  rintro (_ | ⟨layer2, V3⟩) -
  · exact Logs.pure trivial
  exact Logs.pure trivial

/-- `keyGen` evaluates no H at the address of a derived sibling. -/
theorem logs_keyGen (K : Vector UInt8 40) :
    Logs (OffSibling mode S) (keyGen H.logging K S mode) (fun _ => True) := by
  unfold keyGen deriveSeeds
  refine Logs.bind (Q := fun _ => True) ?_ fun r _ => ?_
  · refine Logs.bind (logs_call .paramHash trivial nofun) fun _ _ => ?_
    refine Logs.bind (logs_seed _ _ _ _) fun _ _ => ?_
    exact Logs.bind (logs_seed _ _ _ _) fun _ _ => Logs.pure trivial
  · exact Logs.bind (logs_xmssRoot ⟨mode, S, r.1, r.2⟩ 2 0) fun _ _ => Logs.pure trivial

end Signer

/-- A run of `prunedSubtree` in `Option` that succeeds evaluates each sibling from the built
height and below the height of the result. -/
theorem sibling_of_prunedSubtree {leaf : ℕ → Option Node}
    {parent : ℕ → ℕ → Node → Node → Option Node} {sibling : ℕ → Option Node} {built x : ℕ}
    {top : ℕ} {r : Node × Vector Node top}
    (hr : prunedSubtree leaf parent sibling built x top = some r) {h : ℕ} (hb : built ≤ h)
    (hh : h < top) : ∃ v, sibling h = some v := by
  induction top with
  | zero => omega
  | succ top ih =>
    unfold prunedSubtree at hr
    rw [ite_eq_right (by omega)] at hr
    obtain ⟨r', hr', hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨v, hv, -⟩ := Option.bind_eq_some_iff.mp hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
    · exact ih hr' hlt
    · exact ⟨v, hv⟩

end SiblingCalls

open SiblingCalls

/-- Key generation evaluates no H at the address of a derived sibling (L3P, hop G3 → G3.1). -/
theorem offSibling_keyGen (H : Hashes Id) (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    ∀ q ∈ trace (keyGen H.logging K S mode), OffSibling mode S q :=
  (logs_keyGen K).trace

/-- The honest structure evaluates no H at the address of a derived sibling (L3P, hop
G3 → G3.1). -/
theorem offSibling_structureOn (H : Hashes Id) (k : Seeds) (positions : List UInt32) :
    ∀ q ∈ trace (structureOn H.logging k positions), OffSibling k.mode k.S q :=
  (logs_structureOn k positions).trace

/-- Signing evaluates no H at the address of a derived sibling (L3P, hop G3 → G3.1). -/
theorem offSibling_sign (H : Hashes Id) (sk : SecretKey) (M : Bytes) :
    ∀ q ∈ trace (sign H.logging sk M), OffSibling sk.mode sk.S q :=
  (logs_sign sk M).trace

/-- **The honest structure evaluates every derived sibling on the path** (L3P, hop G3 → G3.1).
If the honest structure on the path of `J` succeeds with hash functions that can fail, then so
does every derived sibling of the tree on the path in each layer, at every height from the built
height and below the height of the tree. -/
theorem derivedSibling_of_structureAt {H : Hashes Option} {k : Seeds} {J : UInt32}
    (hs : structureAt H k J = some ()) (ℓ : Fin 3) {h : ℕ} (hb : builtHeight k.mode ℓ ≤ h)
    (hh : h < height ℓ) : ∃ v, derivedSibling H k.S k.skPrf (pathPos J ℓ) h = some v := by
  have key : ∃ r, xmssTree H k (pathPos J ℓ) = some r := by
    unfold structureAt at hs
    obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨r0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨r1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨r2, h2, -⟩ := Option.bind_eq_some_iff.mp hs
    revert ℓ
    exact fun ℓ => match ℓ with
      | 0 => fun _ _ => ⟨r0, h0⟩
      | 1 => fun _ _ => ⟨r1, h1⟩
      | 2 => fun _ _ => ⟨r2, h2⟩
  obtain ⟨r, hr⟩ := key
  exact sibling_of_prunedSubtree hr (by rw [pathPos_layer]; exact hb)
    (by rw [pathPos_layer]; exact hh)

end Bonsai
