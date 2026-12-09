import ROM.KeyHops
import VCVio.OracleComp.QueryTracking.RandomOracle.Commute

/-!
# Labels of the cells of a key

The secret values of a key are the answers of F along short paths: a one-time secret, then the
seven chain steps above it; a FORS secret, then its leaf. Each such answer is a *cell*, named by
the address of the call of F that computes it. This file has the names, the parent of a cell, the
state in which the cells are lazily drawn labels, and the cache that such a state stands for.

Plan: `fv/plans/proof-direct.md` (direct finish, preimages of a value whose honest input is
hidden; the hidden-input events); `fv/plans/roadblocks.md` (RB-R2).

- `par A` is the parent of the cell at the address `A`: the cell whose value is the payload of
  the honest call of F at `A`. A chain step has the step below it as parent, step 0 has the
  one-time secret, and a FORS leaf has its FORS secret. Every other address has no parent: the
  honest payload there is SK.seed.
- `fCall S input` reads the address and the payload of a call of F under the public seed `S`
  from the input bytes of BLAKE2s.
- `LabCache` holds the drawn labels, as a cache of the lazy random oracle on addresses.
- `Expected s lab A X` says that `X` is the honest payload at `A`: the label of the parent, or
  the secret `s` where there is no parent.
- `labMerge S s main lab` is the cache of the random oracle that a main cache and the labels
  stand for: the point of F at an address with its honest payload reads the label of the address,
  and every other point reads the main cache.
- `LabConflict S s main lab`: the main cache holds a point of F with its honest payload. Off a
  conflict, drawing a label or filling the main cache fills the merged cache at one point
  (`labMerge_draw`, `labMerge_main`).
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

/-! ## Cells and their parents -/

/-- **The parent of a cell.** The cell at the address `A` is the answer of F at `A`; its parent
is the cell whose value is the honest payload of that call. A chain step above step 0 has the
step below as parent, step 0 has the one-time secret of the chain, and a FORS leaf has the FORS
secret of the leaf. At every other address there is no parent: at the two secret addresses,
where the honest payload is SK.seed, and also at the addresses of the other types and of FORS
nodes above the leaves, where no honest call of F exists. The step word of a chain address is not
bounded here, so a chain address at a step beyond the last one has a parent too. -/
def par (A : Address) : Option Address :=
  match A.type with
  | .chain => some (if A.c = 0 then { A with type := .otsSecret } else { A with c := A.c - 1 })
  | .fors => if A.b = 0 then some { A with type := .forsSecret } else none
  | _ => none

theorem par_otsSecret (p : Position) (i : ℕ) : par (p.otsSecret i) = none := rfl

theorem par_forsSecret (p : Position) (x : ℕ) : par (p.forsSecret x) = none := rfl

theorem par_chainStep_zero (p : Position) (i : ℕ) :
    par (p.chainStep i 0) = some (p.otsSecret i) := rfl

theorem par_chainStep_succ (p : Position) (i t : ℕ) (ht : t + 1 < 2 ^ 32) :
    par (p.chainStep i (t + 1)) = some (p.chainStep i t) := by
  have hne : (t + 1).toUInt32 ≠ 0 := by
    intro h
    have := congrArg UInt32.toNat h
    simp only [Nat.toUInt32, UInt32.toNat_ofNat', UInt32.toNat_zero] at this
    rw [Nat.mod_eq_of_lt (by simpa using ht)] at this
    omega
  have hsub : (t + 1).toUInt32 - 1 = t.toUInt32 := by
    apply UInt32.toNat_inj.mp
    simp only [Nat.toUInt32, UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_one]
    have h1 : (t + 1) % 2 ^ 32 = t + 1 := Nat.mod_eq_of_lt (by simpa using ht)
    have h2 : t % 2 ^ 32 = t := Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reducePow] at h1 h2 ⊢
    omega
  simp only [par, Position.chainStep, Position.address, hne, ↓reduceIte, hsub]

theorem par_forsNode_zero (p : Position) (x : ℕ) :
    par (p.forsNode 0 x) = some (p.forsSecret x) := rfl

/-- No cell is its own parent. -/
theorem par_ne_self (A : Address) : par A ≠ some A := by
  intro h
  unfold par at h
  split at h
  · next ht =>
    split at h
    · have := congrArg Address.type (Option.some.inj h)
      simp [ht] at this
    · have := congrArg Address.c (Option.some.inj h)
      simp only at this
      have h2 := congrArg UInt32.toNat this
      rw [UInt32.toNat_sub] at h2
      have := A.c.toNat_lt
      simp only [UInt32.toNat_one] at h2
      omega
  · next ht =>
    split at h
    · have := congrArg Address.type (Option.some.inj h)
      simp [ht] at this
    · cases h
  · cases h

/-- The address of the cell that holds the value at step `t` of chain `i` of the one-time key at
`p`: the one-time secret for step 0, and chain step `t − 1` above it. -/
def chainCell (p : Position) (i : ℕ) : ℕ → Address
  | 0 => p.otsSecret i
  | t + 1 => p.chainStep i t

theorem par_chainCell_succ (p : Position) (i t : ℕ) (ht : t < 2 ^ 32) :
    par (chainCell p i (t + 1)) = some (chainCell p i t) := by
  cases t with
  | zero => exact par_chainStep_zero p i
  | succ t => exact par_chainStep_succ p i t ht

/-! ## Calls of F as points -/

/-- The address and the payload of the call of F under the public seed `S` whose input bytes are
`input`, if there is one. -/
def fCall (S : Node) (input : Bytes) : Option (Address × Node) :=
  match Enc.decode S (.blake2s input) with
  | some (.F S' A X) => if S' = S ∧ fBytes S A X = input then some (A, X) else none
  | _ => none

theorem fCall_fBytes (S : Node) (A : Address) (X : Node) :
    fCall S (fBytes S A X) = some (A, X) := by
  have h := Enc.decode_F S S A X
  rw [point_F] at h
  simp [fCall, h]

theorem eq_of_fCall {S : Node} {input : Bytes} {A : Address} {X : Node}
    (h : fCall S input = some (A, X)) : input = fBytes S A X := by
  unfold fCall at h
  split at h
  · next S' A' X' _ =>
    split at h
    · next hc =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hc.2.symm
    · cases h
  · cases h

/-- The bytes of a call of G are not the bytes of a call of F. -/
theorem fCall_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    fCall S (digitLabel ++ S.toArray ++ A.encode ++ V.toArray ++ be32 c) = none := by
  have h := Enc.decode_G S S A V c
  simp only [Call.point] at h
  unfold fCall
  rw [h]

/-- The bytes of a call of H are not the bytes of a call of F. -/
theorem fCall_H (S : Node) (A : Address) (L R : Node) :
    fCall S (S.toArray ++ zeros 44 ++ A.encode ++ L.toArray ++ R.toArray) = none := by
  have h := Enc.decode_H S S A L R
  simp only [Call.point] at h
  unfold fCall
  rw [h]

/-- The zero node. -/
def zeroNode : Node := Vector.replicate 20 0

/-- A node as an answer at a point of BLAKE2s. -/
def toOut (i : Bytes) (u : Node) : (Point.blake2s i).Out := u

/-- An answer at a point of BLAKE2s as a node. -/
def ofOut (i : Bytes) (u : (Point.blake2s i).Out) : Node := u

@[simp] theorem ofOut_toOut (i : Bytes) (u : Node) : ofOut i (toOut i u) = u := rfl

@[simp] theorem toOut_ofOut (i : Bytes) (u : (Point.blake2s i).Out) : toOut i (ofOut i u) = u :=
  rfl

/-! ## Labels -/

/-- The oracle of labels: one node per address. -/
abbrev labSpec : OracleSpec Address := Address →ₒ Node

/-- The drawn labels: a cache of the lazy random oracle on addresses. -/
abbrev LabCache := labSpec.QueryCache

/-- The honest payload of F at the address `A`, for the secret `s` and the labels `lab`: the
label of the parent of `A` if it is drawn, and `s` if `A` has no parent. -/
def expPayload (s : Node) (lab : LabCache) (A : Address) : Option Node :=
  match par A with
  | some c => lab c
  | none => some s

/-- The payload `X` is linked to the address `A`: the parent of `A` is drawn with the label
`X`. -/
def Linked (lab : LabCache) (A : Address) (X : Node) : Prop :=
  ∃ c, par A = some c ∧ lab c = some X

/-- **The honest payload.** `X` is the honest payload of F at `A` for the secret `s` and the
labels `lab`: the label of the parent of `A`, or `s` if `A` has no parent. An address without
parent need not be a secret address (`par`), so `Expected s lab A s` also holds at addresses at
which no honest call of F exists. The events built from it are larger for that, and their bounds
hold: each logged call of F is charged once, whatever its address. -/
def Expected (s : Node) (lab : LabCache) (A : Address) (X : Node) : Prop :=
  expPayload s lab A = some X

instance (s : Node) (lab : LabCache) (A : Address) (X : Node) : Decidable (Expected s lab A X) :=
  inferInstanceAs (Decidable (_ = _))

theorem expPayload_of_par {s : Node} {lab : LabCache} {A c : Address} (h : par A = some c) :
    expPayload s lab A = lab c := by
  simp only [expPayload, h]

theorem expPayload_of_root {s : Node} {lab : LabCache} {A : Address} (h : par A = none) :
    expPayload s lab A = some s := by
  simp only [expPayload, h]

theorem expected_iff {s : Node} {lab : LabCache} {A : Address} {X : Node} :
    Expected s lab A X ↔ Linked lab A X ∨ (par A = none ∧ X = s) := by
  unfold Expected Linked
  cases hp : par A with
  | none =>
    rw [expPayload_of_root hp]
    simp [eq_comm]
  | some c =>
    rw [expPayload_of_par hp]
    simp

theorem Linked.expected {s : Node} {lab : LabCache} {A : Address} {X : Node}
    (h : Linked lab A X) : Expected s lab A X := expected_iff.mpr (.inl h)

instance (lab : LabCache) (A : Address) (X : Node) : Decidable (Linked lab A X) :=
  match h : par A with
  | some c => decidable_of_iff (lab c = some X)
      ⟨fun hc => ⟨c, h, hc⟩, fun ⟨c', hc', hl⟩ => by
        rw [h] at hc'
        exact (Option.some.inj hc') ▸ hl⟩
  | none => isFalse fun ⟨c', hc', _⟩ => by rw [h] at hc'; cases hc'

/-- The honest payload at an address is unique. -/
theorem Expected.unique {s : Node} {lab : LabCache} {A : Address} {X X' : Node}
    (h : Expected s lab A X) (h' : Expected s lab A X') : X = X' :=
  Option.some.inj (h.symm.trans h')

/-- The honest payload stays the honest payload when labels are added. -/
theorem Expected.mono {s : Node} {lab lab' : LabCache} (hle : lab ≤ lab') {A : Address}
    {X : Node} (h : Expected s lab A X) : Expected s lab' A X := by
  unfold Expected at h ⊢
  cases hp : par A with
  | none =>
    rw [expPayload_of_root hp] at h ⊢
    exact h
  | some c =>
    rw [expPayload_of_par hp] at h ⊢
    exact hle h

/-- Every drawn label has a drawn parent, if it has a parent. -/
def Closed (lab : LabCache) : Prop :=
  ∀ A c, par A = some c → lab A ≠ none → lab c ≠ none

theorem closed_empty : Closed (∅ : LabCache) := fun _ _ _ h => (h rfl).elim

/-- Drawing the label of an address whose parent is drawn keeps the labels closed. -/
theorem Closed.cacheQuery {lab : LabCache} (h : Closed lab) {A : Address} (u : Node)
    (hA : ∀ c, par A = some c → lab c ≠ none) : Closed (lab.cacheQuery A u) := by
  intro B c hB hBl
  by_cases hcA : c = A
  · subst hcA
    rw [QueryCache.cacheQuery_self]
    exact Option.some_ne_none u
  · rw [QueryCache.cacheQuery_of_ne _ _ hcA]
    by_cases hBA : B = A
    · subst hBA
      exact hA c hB
    · rw [QueryCache.cacheQuery_of_ne _ _ hBA] at hBl
      exact h B c hB hBl

/-! ## The merged cache -/

/-- **The cache that a main cache and the labels stand for.** The point of F under `S` at an
address with its honest payload reads the label of the address. Every other point reads the main
cache. -/
def labMergeFn (S s : Node) (main : hashSpec.QueryCache) (lab : LabCache) :
    (t : Point) → Option t.Out
  | .blake2s i =>
    match fCall S i with
    | some (A, X) => if Expected s lab A X then (lab A).map (toOut i) else main (.blake2s i)
    | none => main (.blake2s i)
  | .blake2b i => main (.blake2b i)
  | .blake2bKey40 k i => main (.blake2bKey40 k i)
  | .blake2bKey20 k i => main (.blake2bKey20 k i)

@[inherit_doc labMergeFn]
def labMerge (S s : Node) (main : hashSpec.QueryCache) (lab : LabCache) : hashSpec.QueryCache :=
  .ofFn (labMergeFn S s main lab)

/-- **A conflict.** The main cache holds the point of F at some address with the payload that
`Expected` gives: the label of the parent, or `s` at an address without parent. At the address of
an honest call this is its honest payload, and the merged cache reads the label there, so the
entry of the main cache is not seen. -/
def LabConflict (S s : Node) (main : hashSpec.QueryCache) (lab : LabCache) : Prop :=
  ∃ A X, Expected s lab A X ∧ main (.blake2s (fBytes S A X)) ≠ none

theorem LabConflict.mono {S s : Node} {main main' : hashSpec.QueryCache} {lab lab' : LabCache}
    (h : LabConflict S s main lab) (hm : main ≤ main') (hl : lab ≤ lab') :
    LabConflict S s main' lab' := by
  obtain ⟨A, X, he, hc⟩ := h
  refine ⟨A, X, he.mono hl, ?_⟩
  cases hx : main (.blake2s (fBytes S A X)) with
  | none => exact (hc hx).elim
  | some v => rw [hm hx]; exact Option.some_ne_none v

/-- The merged cache at the point of F with its honest payload reads the label. -/
theorem labMerge_apply_expected {S s : Node} (main : hashSpec.QueryCache) {lab : LabCache}
    {A : Address} {X : Node} (h : Expected s lab A X) :
    labMerge S s main lab (.blake2s (fBytes S A X)) = (lab A).map (toOut _) := by
  show labMergeFn S s main lab (.blake2s (fBytes S A X)) = _
  simp only [labMergeFn, fCall_fBytes]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- The merged cache at a point of F with another payload reads the main cache. -/
theorem labMerge_apply_not_expected {S s : Node} (main : hashSpec.QueryCache) {lab : LabCache}
    {A : Address} {X : Node} (h : ¬ Expected s lab A X) :
    labMerge S s main lab (.blake2s (fBytes S A X)) = main (.blake2s (fBytes S A X)) := by
  show labMergeFn S s main lab (.blake2s (fBytes S A X)) = _
  simp only [labMergeFn, fCall_fBytes]
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-- The merged cache at a point that is not a call of F with its honest payload. -/
theorem labMerge_apply_of_not (S s : Node) (main : hashSpec.QueryCache) (lab : LabCache)
    {t : Point} (h : ∀ A X, t = .blake2s (fBytes S A X) → ¬ Expected s lab A X) :
    labMerge S s main lab t = main t := by
  cases t with
  | blake2s i =>
    cases hi : fCall S i with
    | none =>
      show labMergeFn S s main lab (.blake2s i) = _
      simp only [labMergeFn, hi]
    | some AX =>
      obtain ⟨A, X⟩ := AX
      have hi' := eq_of_fCall hi
      subst hi'
      exact labMerge_apply_not_expected main (h A X rfl)
  | blake2b i => rfl
  | blake2bKey40 k i => rfl
  | blake2bKey20 k i => rfl

/-- The empty labels merged with a main cache that holds no point of F with payload `s`: the
main cache. -/
theorem labMerge_empty {S s : Node} {main : hashSpec.QueryCache}
    (h : ∀ A, par A = none → main (.blake2s (fBytes S A s)) = none) :
    labMerge S s main ∅ = main := by
  refine QueryCache.ext fun t => ?_
  by_cases ht : ∃ A X, t = .blake2s (fBytes S A X) ∧ Expected s (∅ : LabCache) A X
  · obtain ⟨A, X, rfl, he⟩ := ht
    rw [labMerge_apply_expected main he]
    rcases expected_iff.mp he with ⟨c, -, hc⟩ | ⟨hp, rfl⟩
    · cases hc
    · rw [h A hp]
      rfl
  · exact labMerge_apply_of_not S s main ∅ fun A X hA he => ht ⟨A, X, hA, he⟩

/-- **Filling the main cache** at a point that is not a call of F with its honest payload fills
the merged cache there. -/
theorem labMerge_main (S s : Node) (main : hashSpec.QueryCache) (lab : LabCache) {t : Point}
    (h : ∀ A X, t = .blake2s (fBytes S A X) → ¬ Expected s lab A X) (u : t.Out) :
    labMerge S s (main.cacheQuery t u) lab = (labMerge S s main lab).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases ht : t' = t
  · subst ht
    rw [QueryCache.cacheQuery_self, labMerge_apply_of_not S s _ lab h,
      QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ ht]
    by_cases he : ∃ A X, t' = .blake2s (fBytes S A X) ∧ Expected s lab A X
    · obtain ⟨A, X, rfl, he⟩ := he
      rw [labMerge_apply_expected _ he, labMerge_apply_expected _ he]
    · rw [labMerge_apply_of_not S s _ lab fun A X hA hE => he ⟨A, X, hA, hE⟩,
        labMerge_apply_of_not S s _ lab fun A X hA hE => he ⟨A, X, hA, hE⟩,
        QueryCache.cacheQuery_of_ne _ _ ht]

/-- **Drawing a label** at an address with its honest payload fills the merged cache at the
point of that call, when the labels are closed and the new state has no conflict. -/
theorem labMerge_draw {S s : Node} {main : hashSpec.QueryCache} {lab : LabCache} {A : Address}
    {X : Node} (hE : Expected s lab A X) (hA : lab A = none) (hcl : Closed lab) (u : Node)
    (hc : ¬ LabConflict S s main (lab.cacheQuery A u)) :
    labMerge S s main (lab.cacheQuery A u) =
      (labMerge S s main lab).cacheQuery (.blake2s (fBytes S A X)) (toOut _ u) := by
  have hE' : Expected s (lab.cacheQuery A u) A X := hE.mono (QueryCache.le_cacheQuery _ hA)
  refine QueryCache.ext fun t' => ?_
  by_cases ht : t' = .blake2s (fBytes S A X)
  · subst ht
    rw [labMerge_apply_expected _ hE', QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
    rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ ht]
    by_cases hcell : ∃ A' X', t' = .blake2s (fBytes S A' X')
    · obtain ⟨A', X', rfl⟩ := hcell
      by_cases hAA : A' = A
      · subst hAA
        have hX : X' ≠ X := fun e => ht (by rw [e])
        have h1 : ¬ Expected s (lab.cacheQuery A' u) A' X' := fun h => hX (h.unique hE')
        have h2 : ¬ Expected s lab A' X' := fun h => hX (h.unique hE)
        rw [labMerge_apply_not_expected _ h1, labMerge_apply_not_expected _ h2]
      · by_cases hnew : Expected s (lab.cacheQuery A u) A' X'
        · rw [labMerge_apply_expected _ hnew]
          have hlabA' : (lab.cacheQuery A u) A' = lab A' := QueryCache.cacheQuery_of_ne _ _ hAA
          by_cases hold : Expected s lab A' X'
          · rw [labMerge_apply_expected _ hold, hlabA']
          · rw [labMerge_apply_not_expected _ hold]
            have hmain : main (.blake2s (fBytes S A' X')) = none := by
              by_contra hne
              exact hc ⟨A', X', hnew, hne⟩
            -- the parent of `A'` is `A`, which was not drawn
            have hparA : par A' = some A := by
              unfold Expected at hnew hold
              cases hp : par A' with
              | none =>
                rw [expPayload_of_root hp] at hnew hold
                exact (hold hnew).elim
              | some c =>
                rw [expPayload_of_par hp] at hnew hold
                by_cases hcA : c = A
                · rw [hcA]
                · rw [QueryCache.cacheQuery_of_ne _ _ hcA] at hnew
                  exact (hold hnew).elim
            have hnone : lab A' = none := by
              by_contra hne
              exact hcl A' A hparA hne hA
            rw [hmain, hlabA', hnone]
            rfl
        · have hold : ¬ Expected s lab A' X' :=
            fun h => hnew (h.mono (QueryCache.le_cacheQuery _ hA))
          rw [labMerge_apply_not_expected _ hnew, labMerge_apply_not_expected _ hold]
    · rw [labMerge_apply_of_not S s _ _ fun A' X' hA' _ => hcell ⟨A', X', hA'⟩,
        labMerge_apply_of_not S s _ _ fun A' X' hA' _ => hcell ⟨A', X', hA'⟩]

end ROM
