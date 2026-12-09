import Bonsai.Calls
import Roadmap.Attr

/-!
# One honest call per tweak, and the classification of the honest evaluations

Lemma R5 for an arbitrary hash family `H : Hashes Id`. There is no oracle and no probability.

Plan: fv/plans/lemmas.md (R5), fv/plans/proof-direct.md (organization in Lean)

- `Classify.Logs P x Q` is the logged-run predicate: the computation `x` over the logging
  hashes, from a log whose entries satisfy `P`, returns a value that satisfies `Q` and a log
  whose entries satisfy `P`. `Logs.pure`, `Logs.bind`, `Logs.map`, `Logs.ofFnM` and
  `logs_query` are its rules. The auxiliary lemmas are in the namespace `Bonsai.Classify`.
- `HonestCall.eq_of_tweak_eq`: two honest calls of F, H or T with the same role and address are
  the same call. `HonestCall.ofSeed`: an honest call is a call of the key.
- `logs_otsLeaf`, `logs_xmssTree`, `logs_forsTree`: the logged runs of the building blocks
  return the values of `Bonsai.Honest`, and every evaluation they make is classified. They hold
  in both key modes: in the tree of a regular key the built slice consists of nodes of the full
  tree, and above it each parent is H of the leftmost node and the derived sibling, the two
  children that `Bonsai.L3P.prunedNode` names.
- `classified_keyGen`, `classified_sign`, `classified_structureAt`, `classified_structureOn`:
  every evaluation of key generation, of signing and of the honest structure is `Classified`.
-/

namespace Bonsai

open Surface.Spec Roadmap

namespace Classify

/-! ## Logged runs -/

/-- A computation over the logging hashes, started from a log whose entries all satisfy `P`,
returns a value that satisfies `Q` and a log whose entries all satisfy `P`. -/
def Logs {α : Type} (P : Query → Prop) (x : StateT (Array Query) Id α) (Q : α → Prop) : Prop :=
  ∀ log : Array Query, (∀ q ∈ log, P q) → Q (x.run log).run.1 ∧ ∀ q ∈ (x.run log).run.2, P q

namespace Logs

variable {α β : Type} {P : Query → Prop}

/-- A returned value makes no evaluation. -/
theorem pure {a : α} {Q : α → Prop} (h : Q a) : Logs P (pure a) Q :=
  fun _ hlog => ⟨h, hlog⟩

/-- Sequencing: the second computation runs from the log of the first. -/
theorem bind {x : StateT (Array Query) Id α} {f : α → StateT (Array Query) Id β} {Q : α → Prop}
    {R : β → Prop} (hx : Logs P x Q) (hf : ∀ a, Q a → Logs P (f a) R) : Logs P (x >>= f) R := by
  intro log hlog
  obtain ⟨h1, h2⟩ := hx log hlog
  exact hf _ h1 _ h2

/-- The condition on the value can be weakened. -/
theorem mono {x : StateT (Array Query) Id α} {Q Q' : α → Prop} (hx : Logs P x Q)
    (h : ∀ a, Q a → Q' a) : Logs P x Q' :=
  fun log hlog => ⟨h _ (hx log hlog).1, (hx log hlog).2⟩

/-- Mapping a function over the value makes no evaluation. -/
theorem map {x : StateT (Array Query) Id α} {f : α → β} {Q : α → Prop} {R : β → Prop}
    (hx : Logs P x Q) (h : ∀ a, Q a → R (f a)) : Logs P (f <$> x) R :=
  fun log hlog => ⟨h _ (hx log hlog).1, (hx log hlog).2⟩

/-- `Vector.ofFnM` runs the entries in order. -/
theorem ofFnM {n : ℕ} {f : Fin n → StateT (Array Query) Id α} {Q : Fin n → α → Prop}
    (h : ∀ i, Logs P (f i) (Q i)) :
    Logs P (Vector.ofFnM f) (fun v => ∀ i : Fin n, Q i v[i]) := by
  induction n with
  | zero =>
    rw [Vector.ofFnM_zero]
    exact Logs.pure (fun i => i.elim0)
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    refine Logs.bind (ih fun i => h i.castSucc) fun as has => ?_
    refine Logs.bind (h (Fin.last n)) fun a ha => ?_
    refine Logs.pure fun i => ?_
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simpa using has j
    · simpa using ha

/-- The trace of a logged run from the empty log. -/
theorem trace {x : StateT (Array Query) Id α} {Q : α → Prop} (hx : Logs P x Q) :
    ∀ q ∈ Bonsai.trace x, P q :=
  (hx #[] (by simp)).2

end Logs

/-- One evaluation with the logging primitives returns the value of the primitive and pushes one
entry. -/
theorem logs_query (H : Hashes Id) {P : Query → Prop} (pt : Point)
    (h : P ⟨pt, (H.query pt).run⟩) :
    Logs P (H.logging.query pt) (fun out => out = (H.query pt).run) := by
  intro log hlog
  cases pt <;>
  · refine ⟨rfl, fun q hq => ?_⟩
    rcases Array.mem_push.mp hq with hq | rfl
    exacts [hlog q hq, h]

/-! ## One honest call per tweak -/

/-- `Nat.toUInt32` is injective below `2^32`. -/
theorem toUInt32_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : a.toUInt32 = b.toUInt32) : a = b := by
  have := congrArg UInt32.toNat h
  simp at this
  omega

/-- Equal addresses at two positions: the layers, the trees, the types and the words agree. -/
theorem address_eq {p p' : Position} {ty ty' : AddrType} {a b c a' b' c' : UInt32}
    (h : p.address ty a b c = p'.address ty' a' b' c') :
    p.layer = p'.layer ∧ p.tree = p'.tree ∧ ty = ty' ∧ a = a' ∧ b = b' ∧ c = c' := by
  simp only [Position.address, Address.mk.injEq] at h
  have hl : ∀ x y : Fin 3, x.val.toUInt8 = y.val.toUInt8 → x = y := by decide
  exact ⟨hl _ _ h.1, UInt32.toUInt64_inj.mp h.2.1, h.2.2⟩

/-- A position is its layer, its tree and its leaf. -/
theorem position_eq {p p' : Position} (hl : p.layer = p'.layer) (ht : p.tree = p'.tree)
    (hf : p.leaf = p'.leaf) : p = p' := by
  cases p
  cases p'
  simp_all

/-- The honest values of a tree depend on the layer and the tree of the position only. -/
theorem treeNode_congr (H : Hashes Id) (k : Seeds) {p p' : Position} (hl : p.layer = p'.layer)
    (ht : p.tree = p'.tree) : Honest.treeNode H k p = Honest.treeNode H k p' := by
  have : p' = { p with leaf := p'.leaf } := position_eq hl.symm ht.symm rfl
  rw [this]
  exact (Honest.treeNode_leaf H k p p'.leaf).symm

end Classify

open Classify

/-- Every honest call is a call of the key. -/
theorem HonestCall.ofSeed {H : Hashes Id} {k : Seeds} {c : Call} (h : HonestCall H k c) :
    Enc.OfSeed k.S c := by
  cases h <;> exact rfl

/-- **One honest call per tweak** (R5). Two honest calls of F, H or T of one key with the same
role and the same address are the same call. -/
@[roadmap "R5"]
theorem HonestCall.eq_of_tweak_eq {H : Hashes Id} {k : Seeds} {c c' : Call}
    (h : HonestCall H k c) (h' : HonestCall H k c')
    (hr : Enc.role c = Enc.role c') (ha : Enc.address c = Enc.address c') : c = c' := by
  have h16 : ∀ ℓ : Fin 3, height ℓ ≤ 16 := by decide
  have hfors : 18 * 2 ^ forsHeight < 2 ^ 32 := by decide
  have hsteps : chainSteps < 2 ^ 32 := by decide
  cases h with
  | otsSecret p i hi =>
    cases h' with
    | otsSecret p' i' hi' => rw [show p.otsSecret i = p'.otsSecret i' from Option.some.inj ha]
    | chainStep p' i' s' hi' hs' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | forsSecret p' x' hx' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | forsLeaf p' x' hx' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | _ => simp [Enc.role] at hr
  | chainStep p i s hi hs =>
    cases h' with
    | chainStep p' i' s' hi' hs' =>
      obtain ⟨hl, ht, -, hf, hb, hc⟩ := address_eq (Option.some.inj ha)
      obtain rfl := position_eq hl ht hf
      obtain rfl := toUInt32_inj (by omega) (by omega) hb
      obtain rfl := toUInt32_inj (by omega) (by omega) hc
      rfl
    | otsSecret p' i' hi' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | forsSecret p' x' hx' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | forsLeaf p' x' hx' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | _ => simp [Enc.role] at hr
  | otsKey p =>
    cases h' with
    | otsKey p' =>
      obtain ⟨hl, ht, -, hf, -, -⟩ := address_eq (Option.some.inj ha)
      obtain rfl := position_eq hl ht hf
      rfl
    | forsRoots p' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | _ => simp [Enc.role] at hr
  | treeNode p h i hh hi =>
    cases h' with
    | treeNode p' h' i' hh' hi' =>
      have hA : p.treeNode (h + 1) i = p'.treeNode (h' + 1) i' := Option.some.inj ha
      obtain ⟨hl, ht, -, -, hb, hc⟩ := address_eq hA
      have b := h16 p.layer
      have b' := h16 p'.layer
      have e : h + 1 = h' + 1 := toUInt32_inj (by omega) (by omega) hb
      obtain rfl : h = h' := by omega
      have c : i < 2 ^ 16 :=
        Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
      have c' : i' < 2 ^ 16 :=
        Nat.lt_of_lt_of_le hi' (Nat.pow_le_pow_right (by decide) (by omega))
      obtain rfl := toUInt32_inj (by omega) (by omega) hc
      rw [hA, treeNode_congr H k hl ht]
    | forsNode p' h' i' hh' hi' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | _ => simp [Enc.role] at hr
  | forsSecret p x hx =>
    cases h' with
    | forsSecret p' x' hx' => rw [show p.forsSecret x = p'.forsSecret x' from Option.some.inj ha]
    | otsSecret p' i' hi' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | chainStep p' i' s' hi' hs' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | forsLeaf p' x' hx' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | _ => simp [Enc.role] at hr
  | forsLeaf p x hx =>
    cases h' with
    | forsLeaf p' x' hx' =>
      obtain ⟨hl, ht, -, hf, -, hc⟩ := address_eq (Option.some.inj ha)
      obtain rfl := position_eq hl ht hf
      obtain rfl := toUInt32_inj (by omega) (by omega) hc
      rfl
    | otsSecret p' i' hi' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | chainStep p' i' s' hi' hs' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | forsSecret p' x' hx' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | _ => simp [Enc.role] at hr
  | forsNode p h i hh hi =>
    cases h' with
    | forsNode p' h' i' hh' hi' =>
      obtain ⟨hl, ht, -, hf, hb, hc⟩ := address_eq (Option.some.inj ha)
      obtain rfl := position_eq hl ht hf
      have f : forsHeight = 10 := rfl
      have e : h + 1 = h' + 1 := toUInt32_inj (by omega) (by omega) hb
      obtain rfl : h = h' := by omega
      have c : 18 * 2 ^ (forsHeight - (h + 1)) ≤ 18 * 2 ^ forsHeight :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      obtain rfl := toUInt32_inj (by omega) (by omega) hc
      rfl
    | treeNode p' h' i' hh' hi' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | _ => simp [Enc.role] at hr
  | forsRoots p =>
    cases h' with
    | forsRoots p' =>
      obtain ⟨hl, ht, -, hf, -, -⟩ := address_eq (Option.some.inj ha)
      obtain rfl := position_eq hl ht hf
      rfl
    | otsKey p' => exact absurd (address_eq (Option.some.inj ha)).2.2.1 (by decide)
    | _ => simp [Enc.role] at hr

namespace Classify

/-! ## The ten calls under the logging hashes -/

section Calls

variable {H : Hashes Id} {k : Seeds}

/-- A role other than F, H and T is not tweaked. -/
theorem not_isTweaked {c : Call} (hF : Enc.role c ≠ .F) (hH : Enc.role c ≠ .H)
    (hT : Enc.role c ≠ .T) : ¬ IsTweaked c := by
  rintro (h | h | h)
  exacts [hF h, hH h, hT h]

/-- The evaluation of a call of the key, honest if its role is F, H or T, is classified. -/
theorem logs_call (c : Call) (hS : Enc.OfSeed k.S c) (hh : IsTweaked c → HonestCall H k c) :
    Logs (Classified H k) (H.logging.query c.point) (fun out => out = (H.query c.point).run) :=
  logs_query H _ ⟨c, rfl, hS, hh⟩

/-- An honest call of F. -/
theorem logs_F {A : Address} {X : Node} (h : HonestCall H k (.F k.S A X)) :
    Logs (Classified H k) (H.logging.F k.S A X) (fun out => out = (H.F k.S A X).run) :=
  logs_call (.F k.S A X) rfl fun _ => h

/-- An honest call of H. -/
theorem logs_H {A : Address} {L R : Node} (h : HonestCall H k (.H k.S A L R)) :
    Logs (Classified H k) (H.logging.H k.S A L R) (fun out => out = (H.H k.S A L R).run) :=
  logs_call (.H k.S A L R) rfl fun _ => h

/-- An honest call of T. -/
theorem logs_T {A : Address} {X : Array Node} (h : HonestCall H k (.T k.S A X)) :
    Logs (Classified H k) (H.logging.T k.S A X) (fun out => out = (H.T k.S A X).run) :=
  (logs_call (.T k.S A X) rfl fun _ => h).map (by rintro _ rfl; rfl)

/-- A digit hash of the key. -/
theorem logs_G (A : Address) (V : Node) (c : UInt32) :
    Logs (Classified H k) (H.logging.G k.S A V c) (fun out => out = (H.G k.S A V c).run) :=
  logs_call (.G k.S A V c) rfl fun h => absurd h (not_isTweaked nofun nofun nofun)

/-- The first digest stage, for a public key with the seed of the key. -/
theorem logs_I (R : Node) {pk : PublicKey} (M : Bytes) (hpk : pk.S = k.S) :
    Logs (Classified H k) (H.logging.I R pk M) (fun out => out = (H.I R pk M).run) :=
  logs_call (.I R pk M) hpk fun h => absurd h (not_isTweaked nofun nofun nofun)

/-- The digest D with the seed of the key. -/
theorem logs_D (R : Node) (digestI : Vector UInt8 64) :
    Logs (Classified H k) (H.logging.D R k.S digestI)
      (fun out => out = (H.D R k.S digestI).run) :=
  logs_call (.D R k.S digestI) rfl fun h => absurd h (not_isTweaked nofun nofun nofun)

/-- The parameter hash. -/
theorem logs_paramHash :
    Logs (Classified H k) H.logging.paramHash (fun out => out = H.paramHash.run) :=
  logs_call .paramHash trivial fun h => absurd h (not_isTweaked nofun nofun nofun)

/-- A seed derivation. -/
theorem logs_seed (K : Vector UInt8 40) (mode : Mode) (role : SeedRole)
    (hashP : Vector UInt8 64) :
    Logs (Classified H k) (H.logging.seed K mode role hashP)
      (fun out => out = (H.seed K mode role hashP).run) :=
  (logs_call (.seed K mode role hashP) trivial
    fun h => absurd h (not_isTweaked nofun nofun nofun)).map (by rintro _ rfl; rfl)

/-- A randomizer with the seed of the key. -/
theorem logs_randomizer (prf : Node) (M : Bytes) (c : UInt32) :
    Logs (Classified H k) (H.logging.randomizer prf k.S M c)
      (fun out => out = (H.randomizer prf k.S M c).run) :=
  (logs_call (.randomizer prf k.S M c) rfl
    fun h => absurd h (not_isTweaked nofun nofun nofun)).map (by rintro _ rfl; rfl)

/-- A derived sibling with the seed of the key. -/
theorem logs_sibling (prf : Node) (A : Address) :
    Logs (Classified H k) (H.logging.sibling prf k.S A)
      (fun out => out = (H.sibling prf k.S A).run) :=
  (logs_call (.sibling prf k.S A) rfl
    fun h => absurd h (not_isTweaked nofun nofun nofun)).map (by rintro _ rfl; rfl)

end Calls

/-! ## One-time keys -/

section Signer

variable {H : Hashes Id} {k : Seeds}

/-- The secret of chain `i`, for `i < 53`. -/
theorem logs_otsSecret (p : Position) {i : ℕ} (hi : i < 53) :
    Logs (Classified H k) (otsSecret H.logging k p i) (fun out => out = (otsSecret H k p i).run) :=
  logs_F (HonestCall.otsSecret p i hi)

/-- The steps `start` to `start + n − 1` of an honest chain, from the honest value at `start`. -/
theorem logs_chainSteps (p : Position) {i : ℕ} (hi : i < 53) (n start : ℕ)
    (h : start + n ≤ chainSteps) :
    Logs (Classified H k)
      ((List.range' start n).foldlM (fun value s => H.logging.F k.S (p.chainStep i s) value)
        (Honest.chainValue H k p i start))
      (fun out => out = Honest.chainValue H k p i (start + n)) := by
  induction n generalizing start with
  | zero => exact Logs.pure rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldlM_cons]
    refine Logs.bind (logs_F (HonestCall.chainStep p i start hi (by omega))) ?_
    rintro _ rfl
    rw [← Honest.chainValue_succ, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (start + 1) (by omega)

/-- The logged run of `otsChainValue` returns the honest chain value, for a chain below 53 and
a step up to 7. -/
theorem logs_otsChainValue (p : Position) {i s : ℕ} (hi : i < 53) (hs : s ≤ chainSteps) :
    Logs (Classified H k) (otsChainValue H.logging k p i s)
      (fun out => out = Honest.chainValue H k p i s) := by
  unfold otsChainValue
  refine Logs.bind (logs_otsSecret p hi) ?_
  rintro _ rfl
  rw [← Honest.chainValue_zero]
  have := logs_chainSteps (H := H) (k := k) p hi s 0 (by omega)
  simpa [chain] using this

/-- The logged run of `otsLeaf` returns the honest one-time public key. -/
theorem logs_otsLeaf (p : Position) :
    Logs (Classified H k) (otsLeaf H.logging k p) (fun out => out = Honest.otsLeaf H k p) := by
  unfold Surface.Spec.otsLeaf
  refine Logs.bind
    (Logs.ofFnM fun i : Fin 53 => logs_otsChainValue p i.isLt (Nat.le_refl _)) ?_
  intro ends hends
  have : ends = Honest.chainEnds H k p := by
    apply Vector.ext
    intro i hi
    simpa [Honest.chainEnds] using hends ⟨i, hi⟩
  subst this
  rw [Honest.otsLeaf_eq]
  exact logs_T (HonestCall.otsKey p)

/-! ## Trees -/

/-- The logged run of `subtree` over `n` adjacent trees of height `top`: the leaves and the
parents are evaluated at the values of the full tree, and the node returned is its node. -/
theorem logs_subtree {P : Query → Prop} {leaf : ℕ → StateT (Array Query) Id Node}
    {parent : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node} (leafV : ℕ → Node)
    (parentV : ℕ → ℕ → Node → Node → Node) (n top x : ℕ)
    (hleaf : ∀ i, i < n * 2 ^ top → Logs P (leaf i) (fun out => out = leafV i))
    (hparent : ∀ h i, h < top → i < n * 2 ^ (top - (h + 1)) →
      Logs P
        (parent (h + 1) i (L3.node leafV parentV h (2 * i)) (L3.node leafV parentV h (2 * i + 1)))
        (fun out => out = L3.node leafV parentV (h + 1) i)) :
    ∀ h i, h ≤ top → i < n * 2 ^ (top - h) →
      Logs P (subtree leaf parent x h i) (fun r => r.1 = L3.node leafV parentV h i) := by
  intro h
  induction h with
  | zero =>
    intro i _ hi
    unfold subtree
    refine Logs.bind (hleaf i hi) ?_
    rintro _ rfl
    exact Logs.pure rfl
  | succ h ih =>
    intro i hh hi
    have hpow : 2 ^ (top - h) = 2 * 2 ^ (top - (h + 1)) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    have hlt : 2 * i + 1 < n * 2 ^ (top - h) := by
      rw [hpow, Nat.mul_left_comm]
      omega
    unfold subtree
    refine Logs.bind (ih (2 * i) (by omega) (by omega)) ?_
    rintro ⟨left, pathLeft⟩ hl
    refine Logs.bind (ih (2 * i + 1) (by omega) hlt) ?_
    rintro ⟨right, pathRight⟩ hr
    obtain rfl : left = _ := hl
    obtain rfl : right = _ := hr
    refine Logs.bind (hparent h i (by omega) hi) ?_
    rintro _ rfl
    exact Logs.pure rfl

/-- The logged run of `prunedSubtree`: the built slice is evaluated as `subtree`, and above it
the derived siblings and the parents of the leftmost nodes. The node returned is the leftmost
node of the pruned tree. -/
theorem logs_prunedSubtree {P : Query → Prop} {leaf : ℕ → StateT (Array Query) Id Node}
    {parent : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node}
    {sibling : ℕ → StateT (Array Query) Id Node} (leafV : ℕ → Node)
    (parentV : ℕ → ℕ → Node → Node → Node) (siblingV : ℕ → Node) (built x top : ℕ)
    (hleaf : ∀ i, i < 2 ^ built → Logs P (leaf i) (fun out => out = leafV i))
    (hparent : ∀ h i, h < built → i < 2 ^ (built - (h + 1)) →
      Logs P
        (parent (h + 1) i (L3.node leafV parentV h (2 * i)) (L3.node leafV parentV h (2 * i + 1)))
        (fun out => out = L3.node leafV parentV (h + 1) i))
    (hsibling : ∀ h, built ≤ h → h < top → Logs P (sibling h) (fun out => out = siblingV h))
    (hspine : ∀ h, built ≤ h → h < top →
      Logs P (parent (h + 1) 0 (L3P.spine leafV parentV siblingV built h) (siblingV h))
        (fun out => out =
          parentV (h + 1) 0 (L3P.spine leafV parentV siblingV built h) (siblingV h))) :
    ∀ h, h ≤ top → Logs P (prunedSubtree leaf parent sibling built x h)
      (fun r => r.1 = L3P.spine leafV parentV siblingV built h) := by
  have hslice : ∀ h, h ≤ built → Logs P (subtree leaf parent x h 0)
      (fun r => r.1 = L3P.spine leafV parentV siblingV built h) := by
    intro h hh
    rw [L3P.spine_of_le leafV parentV siblingV built hh]
    exact logs_subtree leafV parentV 1 built x (fun i hi => hleaf i (by omega))
      (fun h i hh hi => hparent h i hh (by omega)) h 0 hh
      (by have := Nat.two_pow_pos (built - h); omega)
  intro h
  induction h with
  | zero =>
    intro _
    unfold prunedSubtree
    exact hslice 0 (Nat.zero_le _)
  | succ h ih =>
    intro hh
    unfold prunedSubtree
    split
    · rename_i hle
      exact hslice (h + 1) hle
    · rename_i hgt
      refine Logs.bind (ih (by omega)) ?_
      rintro ⟨left, path⟩ hl
      obtain rfl : left = _ := hl
      refine Logs.bind (hsibling h (by omega) (by omega)) ?_
      rintro _ rfl
      refine Logs.bind (hspine h (by omega) (by omega)) ?_
      rintro _ rfl
      refine Logs.pure ?_
      rw [L3P.spine_succ_of_le leafV parentV siblingV built (by omega)]

/-- The built height of a layer is at most its height. -/
theorem builtHeight_le (mode : Mode) (layer : Fin 3) : builtHeight mode layer ≤ height layer := by
  cases mode <;> revert layer <;> decide

/-- The logged run of `xmssTree` returns the honest root of the tree, in both modes. -/
theorem logs_xmssTree (p : Position) :
    Logs (Classified H k) (xmssTree H.logging k p) (fun r => r.1 = Honest.treeRoot H k p) := by
  have hb := builtHeight_le k.mode p.layer
  rw [Honest.treeRoot, Honest.treeNode, L3P.prunedNode_zero]
  refine logs_prunedSubtree _ _ _ _ _ (height p.layer) (fun i _ => logs_otsLeaf _) ?_ ?_ ?_
    (height p.layer) (Nat.le_refl _)
  · intro h i hh hi
    have hc := HonestCall.treeNode (H := H) (k := k) p h i (by omega)
      (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [Honest.treeNode] at hc
    rw [L3P.prunedNode_of_le _ _ _ _ (Nat.le_of_lt hh) (Or.inr hh),
      L3P.prunedNode_of_le _ _ _ _ (Nat.le_of_lt hh) (Or.inr hh)] at hc
    exact logs_H hc
  · intro h _ _
    exact logs_sibling _ _
  · intro h hh hlt
    have hc := HonestCall.treeNode (H := H) (k := k) p h 0 hlt (Nat.two_pow_pos _)
    simp only [Honest.treeNode, Nat.mul_zero, Nat.zero_add] at hc
    rw [L3P.prunedNode_zero, L3P.prunedNode_sibling _ _ _ _ hh Nat.one_ne_zero] at hc
    exact logs_H hc

/-- The logged run of `xmssRoot`. -/
theorem logs_xmssRoot (layer : Fin 3) (tree : UInt32) :
    Logs (Classified H k) (xmssRoot H.logging k layer tree) (fun _ => True) :=
  (logs_xmssTree _).map fun _ _ => trivial

/-! ## FORS -/

/-- The logged run of `forsSecret` returns the honest FORS secret, for an index below
`18 · 2^10`. -/
theorem logs_forsSecret (p : Position) {x : ℕ} (hx : x < 18 * 2 ^ forsHeight) :
    Logs (Classified H k) (forsSecret H.logging k p x)
      (fun out => out = Honest.forsSecret H k p x) :=
  logs_F (HonestCall.forsSecret p x hx)

/-- The logged run of `forsTree` returns the honest root of the tree. -/
theorem logs_forsTree (p : Position) {t : ℕ} (ht : t < 18) (index : ℕ) :
    Logs (Classified H k) (forsTree H.logging k p t index)
      (fun r => r.1 = Honest.forsNode H k p forsHeight t) := by
  refine logs_subtree (Honest.forsLeaf H k p) (forsParentFn H k.S p) 18 forsHeight index ?_ ?_
    forsHeight t (Nat.le_refl _) (by omega)
  · intro x hx
    refine Logs.bind (logs_forsSecret p hx) ?_
    rintro _ rfl
    exact logs_F (HonestCall.forsLeaf p x hx)
  · intro h i hh hi
    exact logs_H (HonestCall.forsNode p h i hh hi)

/-- The logged run of `forsSign`, for indices below `2^10`. -/
theorem logs_forsSign (p : Position) (indices : Vector ℕ 18)
    (hidx : ∀ t : Fin 18, indices[t] < 2 ^ forsHeight) :
    Logs (Classified H k) (forsSign H.logging k p indices) (fun _ => True) := by
  unfold forsSign
  refine Logs.bind
    (Logs.ofFnM (Q := fun t r => r.1 = Honest.forsNode H k p forsHeight t) fun t => ?_) ?_
  · refine Logs.bind (logs_forsTree p t.isLt _) ?_
    rintro ⟨root, path⟩ hroot
    have hx : 2 ^ forsHeight * t.val + indices[t] < 18 * 2 ^ forsHeight := by
      have hi := hidx t
      have := t.isLt
      have f : forsHeight = 10 := rfl
      rw [f] at hi ⊢
      omega
    refine Logs.bind (logs_forsSecret p hx) ?_
    rintro _ rfl
    exact Logs.pure hroot
  · intro trees htrees
    have : trees.map (·.1) = Honest.forsRoots H k p := by
      apply Vector.ext
      intro i hi
      simpa [Honest.forsRoots] using htrees ⟨i, hi⟩
    refine Logs.bind (Q := fun _ => True) ?_ fun _ _ => Logs.pure trivial
    rw [this]
    exact (logs_T (HonestCall.forsRoots p)).mono fun _ _ => trivial

/-! ## Counter searches and one-time signatures -/

/-- The logged run of a counter search: a result that the search returns is a result of an
attempt. -/
theorem logs_searchFrom {α : Type} {P : Query → Prop}
    {attempt : UInt32 → StateT (Array Query) Id (Option α)} {Q : α → Prop}
    (h : ∀ c, Logs P (attempt c) (fun r => ∀ a, r = some a → Q a)) (fuel : ℕ) (c : UInt32) :
    Logs P (searchFrom attempt fuel c) (fun r => ∀ c a, r = some (c, a) → Q a) := by
  induction fuel generalizing c with
  | zero => exact Logs.pure (by simp)
  | succ fuel ih =>
    unfold searchFrom
    refine Logs.bind (h c) ?_
    rintro (_ | result) hr
    · exact ih _
    · refine Logs.pure ?_
      rintro _ _ ⟨⟩
      exact hr _ rfl

/-- The logged run of the counter search of a one-time key: the digits that it returns are at
most 7. -/
theorem logs_otsCounter (p : Position) (V : Node) :
    Logs (Classified H k) (otsCounter H.logging k.S p V)
      (fun r => ∀ c d, r = some (c, d) → ∀ i : Fin 53, d[i] ≤ chainSteps) := by
  refine logs_searchFrom (fun c => ?_) _ _
  refine Logs.bind (logs_G _ _ _) fun G _ => Logs.pure ?_
  intro d hd i
  split at hd
  · obtain rfl : digits G = d := by simpa using hd
    rw [digits_getElem]
    exact digit_le _ _
  · cases hd

/-- The logged run of `otsSign`. -/
theorem logs_otsSign (p : Position) (V : Node) :
    Logs (Classified H k) (otsSign H.logging k p V) (fun _ => True) := by
  unfold otsSign
  refine Logs.bind (logs_otsCounter p V) ?_
  rintro (_ | ⟨counter, d⟩) hr
  · exact Logs.pure trivial
  · refine Logs.bind (Q := fun _ => True) ?_ fun _ _ => Logs.pure trivial
    exact (Logs.ofFnM fun i : Fin 53 =>
      logs_otsChainValue p i.isLt (hr counter d rfl i)).mono fun _ _ => trivial

/-- The logged run of `xmssSign`. -/
theorem logs_xmssSign (p : Position) (V : Node) :
    Logs (Classified H k) (xmssSign H.logging k p V) (fun _ => True) := by
  unfold xmssSign
  refine Logs.bind (logs_otsSign p V) ?_
  rintro (_ | ⟨counter, chains⟩) -
  · exact Logs.pure trivial
  · refine Logs.bind (logs_xmssTree p) ?_
    rintro ⟨root, path⟩ -
    exact Logs.pure trivial

/-- The zero indices are below `2^10`. -/
theorem replicate_zero_lt (t : Fin 18) : (Vector.replicate 18 0)[t] < 2 ^ forsHeight := by
  rw [Fin.getElem_fin, Vector.getElem_replicate]
  exact Nat.two_pow_pos forsHeight

/-- The logged run of `signedNode`. -/
theorem logs_signedNode (p : Position) :
    Logs (Classified H k) (signedNode H.logging k p) (fun _ => True) := by
  unfold signedNode
  split
  · exact (logs_forsSign p _ replicate_zero_lt).map fun _ _ => trivial
  · exact logs_xmssRoot _ _
  · exact logs_xmssRoot _ _

/-! ## The honest structure -/

/-- The logged run of `structureAt`. -/
theorem logs_structureAt (J : UInt32) :
    Logs (Classified H k) (structureAt H.logging k J) (fun _ => True) := by
  unfold structureAt
  refine Logs.bind (logs_forsSign _ _ replicate_zero_lt) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree _) fun _ _ => ?_
  refine Logs.bind (logs_signedNode _) fun _ _ => ?_
  refine Logs.bind (logs_otsCounter _ _) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree _) fun _ _ => ?_
  refine Logs.bind (logs_signedNode _) fun _ _ => ?_
  refine Logs.bind (logs_otsCounter _ _) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree _) fun _ _ => ?_
  refine Logs.bind (logs_signedNode _) fun _ _ => ?_
  exact Logs.bind (logs_otsCounter _ _) fun _ _ => Logs.pure trivial

/-- The logged run of `structureOn`. -/
theorem logs_structureOn (positions : List UInt32) :
    Logs (Classified H k) (structureOn H.logging k positions) (fun _ => True) := by
  unfold structureOn
  induction positions with
  | nil => exact Logs.pure trivial
  | cons J rest ih =>
    show Logs _ (structureAt H.logging k J >>= fun _ => rest.forM (structureAt H.logging k)) _
    exact Logs.bind (logs_structureAt J) fun _ _ => ih

/-! ## Signing -/

/-- The logged run of `messageDigest`, for a public key with the seed of the key. -/
theorem logs_messageDigest (R : Node) {pk : PublicKey} (M : Bytes) (hpk : pk.S = k.S) :
    Logs (Classified H k) (messageDigest H.logging R pk M) (fun _ => True) := by
  unfold messageDigest
  refine Logs.bind (logs_I R M hpk) fun _ _ => ?_
  rw [hpk]
  exact (logs_D _ _).mono fun _ _ => trivial

/-- The logged run of `findRandomizer`. -/
theorem logs_findRandomizer (sk : SecretKey) (M : Bytes) :
    Logs (Classified H sk.toSeeds) (findRandomizer H.logging sk M) (fun _ => True) := by
  refine (logs_searchFrom (Q := fun _ => True) (fun c => ?_) _ _).mono fun _ _ => trivial
  unfold randomizerCandidate
  refine Logs.bind (logs_randomizer _ _ _) fun _ _ => ?_
  refine Logs.bind (logs_messageDigest _ _ rfl) fun _ _ => ?_
  exact Logs.pure fun _ _ => trivial

/-- The logged run of `signDetail`. -/
theorem logs_signDetail (sk : SecretKey) (M : Bytes) :
    Logs (Classified H sk.toSeeds) (signDetail H.logging sk M) (fun _ => True) := by
  unfold signDetail
  refine Logs.bind (logs_findRandomizer sk M) ?_
  rintro (_ | ⟨randomizerCounter, R, D⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_forsSign _ _ (forsIndices_lt D)) ?_
  rintro ⟨V0, fors⟩ -
  refine Logs.bind (logs_xmssSign _ _) ?_
  rintro (_ | ⟨layer0, V1⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_xmssSign _ _) ?_
  rintro (_ | ⟨layer1, V2⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_xmssSign _ _) ?_
  rintro (_ | ⟨layer2, V3⟩) -
  · exact Logs.pure trivial
  exact Logs.pure trivial

/-- The logged run of `sign`. -/
theorem logs_sign (sk : SecretKey) (M : Bytes) :
    Logs (Classified H sk.toSeeds) (sign H.logging sk M) (fun _ => True) := by
  unfold sign
  exact Logs.bind (logs_signDetail sk M) fun _ _ => Logs.pure trivial

/-! ## Key generation -/

/-- The logged run of `deriveSeeds` returns the seeds of the plain run. -/
theorem logs_deriveSeeds (K : Vector UInt8 40) (mode : Mode) :
    Logs (Classified H k) (deriveSeeds H.logging K mode)
      (fun r => r = (deriveSeeds H K mode).run) := by
  unfold deriveSeeds
  refine Logs.bind logs_paramHash ?_
  rintro _ rfl
  refine Logs.bind (logs_seed _ _ _ _) ?_
  rintro _ rfl
  refine Logs.bind (logs_seed _ _ _ _) ?_
  rintro _ rfl
  exact Logs.pure rfl

end Signer

end Classify

/-! ## Classification -/

/-- Every evaluation that key generation makes is a call of the generated key, and an honest
call if its role is F, H or T. -/
theorem classified_keyGen (H : Hashes Id) (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    ∀ q ∈ trace (keyGen H.logging K S mode), Classified H (keyGen H K S mode).run.toSeeds q := by
  refine Logs.trace (Q := fun _ => True) ?_
  have hk : (keyGen H K S mode).run.toSeeds =
      { mode, S, skSeed := (deriveSeeds H K mode).run.1, skPrf := (deriveSeeds H K mode).run.2 } :=
    rfl
  rw [hk]
  unfold keyGen
  refine Logs.bind (logs_deriveSeeds K mode) ?_
  rintro _ rfl
  exact Logs.bind (logs_xmssRoot 2 0) fun _ _ => Logs.pure trivial

/-- Every evaluation that signing makes is a call of the key, and an honest call if its role is
F, H or T. -/
theorem classified_sign (H : Hashes Id) (sk : SecretKey) (M : Bytes) :
    ∀ q ∈ trace (sign H.logging sk M), Classified H sk.toSeeds q :=
  (logs_sign sk M).trace

/-- Every evaluation that the honest structure on the path of `J` makes is a call of the key,
and an honest call if its role is F, H or T. -/
theorem classified_structureAt (H : Hashes Id) (k : Seeds) (J : UInt32) :
    ∀ q ∈ trace (structureAt H.logging k J), Classified H k q :=
  (logs_structureAt J).trace

/-- Every evaluation that the honest structure on the paths of a list of positions makes is a
call of the key, and an honest call if its role is F, H or T. -/
theorem classified_structureOn (H : Hashes Id) (k : Seeds) (positions : List UInt32) :
    ∀ q ∈ trace (structureOn H.logging k positions), Classified H k q :=
  (logs_structureOn positions).trace

end Bonsai
