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
- `Classified.offSibling`: a classified evaluation is off the derived siblings. An evaluation at
  the point of a call of H of the key is that call (`Enc.point_injOn_ofSeed`), so it is an honest
  call, and the tree nodes of `Bonsai.HonestCall` are those of the built slice, where index 1
  occurs only below the built height, and the leftmost nodes above it.
- `offSibling_keyGen`, `offSibling_structureOn`, `offSibling_sign`: this holds for every
  evaluation of key generation, of the honest structure and of signing, by the classification of
  `Bonsai/Classify.lean`.
- `derivedSibling_of_structureAt`: the honest structure on the path of `J`, as a computation that
  can fail, succeeds only if every derived sibling of the three trees on the path does.
  `SiblingCalls.sibling_of_prunedSubtree` is its statement for `prunedSubtree`.
-/

namespace Bonsai

open Surface.Spec

/-- The evaluation `q` is not a call of H under the public seed `S` at the address of a derived
sibling of a key of mode `mode`: height `h` from the built height and below the height of the
tree, index 1. For a custody key there are no such heights. -/
def OffSibling (mode : Mode) (S : Node) (q : Query) : Prop :=
  ∀ (p : Position) (h : ℕ) (L R : Node), builtHeight mode p.layer ≤ h → h < height p.layer →
    q.point ≠ (Call.H S (p.treeNode h 1) L R).point

open Classify in
/-- **A classified evaluation is off the derived siblings.** An evaluation at the point of a call
of H at the address of a derived sibling would be that call, hence an honest call of H: a tree
node of height `h` and index 1 with `h` at least the built height, which `HonestCall.treeNode`
excludes. -/
theorem Classified.offSibling {H : Hashes Id} {k : Seeds} {q : Query} (hq : Classified H k q) :
    OffSibling k.mode k.S q := by
  obtain ⟨c, hp, hS, hc⟩ := hq
  intro p h L R hb hh he
  obtain rfl : c = .H k.S (p.treeNode h 1) L R :=
    Enc.point_injOn_ofSeed k.S hS rfl (hp.symm.trans he)
  have honest := hc (.inr (.inl rfl))
  generalize hA : p.treeNode h 1 = A at honest
  have h16 : ∀ ℓ : Fin 3, height ℓ ≤ 16 := by decide
  cases honest with
  | treeNode p' h' i hh' hi =>
    obtain ⟨hl, -, -, -, h1, h2⟩ := address_eq hA
    have b := h16 p.layer
    have b' := h16 p'.layer
    have s' := builtHeight_le k.mode p'.layer
    obtain rfl : h = h' + 1 := toUInt32_inj (by omega) (by omega) h1
    rw [hl] at hb
    rw [Nat.sub_eq_zero_of_le hb, Nat.pow_zero] at hi
    obtain rfl : i = 0 := by omega
    exact absurd h2 (by decide)
  | forsNode p' h' i hh' hi => exact absurd (address_eq hA).2.2.1 (by decide)

namespace SiblingCalls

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
  fun q hq => (classified_keyGen H K S mode q hq).offSibling

/-- The honest structure evaluates no H at the address of a derived sibling (L3P, hop
G3 → G3.1). -/
theorem offSibling_structureOn (H : Hashes Id) (k : Seeds) (positions : List UInt32) :
    ∀ q ∈ trace (structureOn H.logging k positions), OffSibling k.mode k.S q :=
  fun q hq => (classified_structureOn H k positions q hq).offSibling

/-- Signing evaluates no H at the address of a derived sibling (L3P, hop G3 → G3.1). -/
theorem offSibling_sign (H : Hashes Id) (sk : SecretKey) (M : Bytes) :
    ∀ q ∈ trace (sign H.logging sk M), OffSibling sk.mode sk.S q :=
  fun q hq => (classified_sign H sk M q hq).offSibling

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
