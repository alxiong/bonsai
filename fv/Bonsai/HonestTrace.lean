import Bonsai.Calls

/-!
# Honest calls are evaluated by the honest structure

For an arbitrary hash family `H : Hashes Id`, every honest call that the collision events name on
the path of a position `J` is among the evaluations of `structureAt` with the logging hashes.
There is no oracle and no probability.

Plan: fv/plans/proof-direct.md (organization in Lean: honest calls are evaluated by the honest
structure)

The auxiliary definitions and lemmas are in the namespace `Bonsai.HonestTrace`.

- `Runs x a P`: from every log, the computation `x` over the logging hashes returns `a` and
  appends evaluations, among them the point of every call of `P`. The lemmas `…_runs` state it
  for the functions of the specification, with the value in the monad `Id` as `a`.
- `OtsCalls`, `TreeCalls`, `ForsCalls`: the calls of one one-time key, of one tree as `xmssTree`
  builds it, and of one FORS instance. `StructureCalls` is their union on the path of `J`, with
  the digit hash at the counter that each search returns, and `structureAt_runs` says that
  `structureAt` evaluates them.
- `path_evaluated_of_built`: the calls of `PathCall` are evaluated when the leaf of every position
  on the path of `J` is in the slice that the key builds. `path_evaluated` is the case of a
  custody key, where the slice is the tree.
- `digit_evaluated`: the search of each one-time key on the path evaluates the digit hash at the
  counter it returns.
-/

namespace Bonsai

open Surface.Spec Roadmap

namespace HonestTrace

/-! ## Logged runs -/

/-- From every log, the computation `x` returns `a` and appends evaluations, among them the point
of every call of `P`. -/
def Runs {α : Type} (x : StateT (Array Query) Id α) (a : α) (P : Call → Prop) : Prop :=
  ∀ log : Array Query, ∃ ext : Array Query, x.run log = (a, log ++ ext) ∧
    ∀ c, P c → ∃ q ∈ ext, q.point = c.point

namespace Runs

variable {α β : Type} {x : StateT (Array Query) Id α} {a : α} {P Q : Call → Prop}

/-- A computation evaluates every call of a smaller set. -/
theorem mono (h : Runs x a P) (hQ : ∀ c, Q c → P c) : Runs x a Q := fun log =>
  let ⟨ext, he, hP⟩ := h log
  ⟨ext, he, fun c hc => hP c (hQ c hc)⟩

/-- The returned value, up to equality. -/
theorem val {b : α} (h : Runs x a P) (e : a = b) : Runs x b P := e ▸ h

/-- `pure` evaluates nothing. -/
protected theorem pure (a : α) : Runs (pure a) a (fun _ => False) := fun log =>
  ⟨#[], by rw [Array.append_empty]; rfl, fun _ h => h.elim⟩

/-- A bind evaluates the calls of both parts. -/
protected theorem bind {f : α → StateT (Array Query) Id β} {b : β} (hx : Runs x a P)
    (hf : Runs (f a) b Q) : Runs (x >>= f) b (fun c => P c ∨ Q c) := by
  intro log
  obtain ⟨e₁, h₁, hP⟩ := hx log
  obtain ⟨e₂, h₂, hQ⟩ := hf (log ++ e₁)
  refine ⟨e₁ ++ e₂, ?_, ?_⟩
  · show (f (x.run log).1).run (x.run log).2 = _
    rw [h₁]
    show (f a).run (log ++ e₁) = _
    rw [h₂, Array.append_assoc]
  · rintro c (hc | hc)
    · obtain ⟨q, hq, hpt⟩ := hP c hc
      exact ⟨q, Array.mem_append.mpr (Or.inl hq), hpt⟩
    · obtain ⟨q, hq, hpt⟩ := hQ c hc
      exact ⟨q, Array.mem_append.mpr (Or.inr hq), hpt⟩

/-- A bind with a pure continuation evaluates the calls of its first part. -/
protected theorem bind_pure {g : α → β} (hx : Runs x a P) :
    Runs (x >>= fun v => pure (g v)) (g a) P := by
  intro log
  obtain ⟨ext, he, hP⟩ := hx log
  refine ⟨ext, ?_, hP⟩
  show (g (x.run log).1, (x.run log).2) = _
  rw [he]

/-- A map evaluates the calls of its argument. -/
protected theorem map (f : α → β) (h : Runs x a P) : Runs (f <$> x) (f a) P := by
  intro log
  obtain ⟨ext, he, hP⟩ := h log
  refine ⟨ext, ?_, hP⟩
  show (f (x.run log).1, (x.run log).2) = _
  rw [he]

/-- The calls of a computation are evaluated in its trace. -/
theorem evaluated (h : Runs x a P) {c : Call} (hc : P c) : Evaluated (trace x) c := by
  obtain ⟨ext, he, hP⟩ := h #[]
  obtain ⟨q, hq, hpt⟩ := hP c hc
  refine ⟨q, ?_, hpt⟩
  show q ∈ (x.run #[]).2
  rw [he]
  simpa using hq

end Runs

/-! ## The four roles under logging -/

section Roles

variable (H : Hashes Id)

/-- A computation that returns `a` and pushes the evaluation `q` evaluates the point of `q`. -/
theorem Runs.single {α : Type} {x : StateT (Array Query) Id α} {a : α} (q : Query)
    (h : ∀ log, x.run log = (a, log.push q)) : Runs x a (fun c => c.point = q.point) := fun log =>
  ⟨#[q], by rw [h, Array.push_eq_append], fun _ hc => ⟨q, by simp, hc.symm⟩⟩

/-- An evaluation of a primitive under logging returns the value of the primitive and logs the
point. -/
theorem query_runs (pt : Point) :
    Runs (H.logging.query pt) (H.query pt).run (fun c => c.point = pt) := by
  cases pt with
  | blake2s input => exact Runs.single ⟨.blake2s input, (H.blake2s input).run⟩ (fun _ => rfl)
  | blake2b input => exact Runs.single ⟨.blake2b input, (H.blake2b input).run⟩ (fun _ => rfl)
  | blake2bKey40 key input =>
    exact Runs.single ⟨.blake2bKey40 key input, (H.blake2bKey40 key input).run⟩ (fun _ => rfl)
  | blake2bKey20 key input =>
    exact Runs.single ⟨.blake2bKey20 key input, (H.blake2bKey20 key input).run⟩ (fun _ => rfl)

/-- F under logging. -/
theorem F_runs (S : Node) (A : Address) (X : Node) :
    Runs (H.logging.F S A X) (H.F S A X).run (fun c => c = .F S A X) :=
  (query_runs H _).mono (fun _ hc => hc ▸ rfl)

/-- G under logging. -/
theorem G_runs (S : Node) (A : Address) (V : Node) (c : UInt32) :
    Runs (H.logging.G S A V c) (H.G S A V c).run (fun c' => c' = .G S A V c) :=
  (query_runs H _).mono (fun _ hc => hc ▸ rfl)

/-- H under logging. -/
theorem H_runs (S : Node) (A : Address) (L R : Node) :
    Runs (H.logging.H S A L R) (H.H S A L R).run (fun c => c = .H S A L R) :=
  (query_runs H _).mono (fun _ hc => hc ▸ rfl)

/-- T under logging. -/
theorem T_runs (S : Node) (A : Address) (X : Array Node) :
    Runs (H.logging.T S A X) (H.T S A X).run (fun c => c = .T S A X) :=
  ((query_runs H _).map first20).mono (fun _ hc => hc ▸ rfl)

/-- The derived sibling under logging. -/
theorem sibling_runs (prf S : Node) (A : Address) :
    Runs (H.logging.sibling prf S A) (H.sibling prf S A).run (fun _ => False) :=
  ((query_runs H _).map first20).mono (fun _ hc => hc.elim)

end Roles

/-! ## Combinators -/

section Combinators

variable {α : Type}

/-- `Vector.ofFnM` evaluates the calls of every entry. -/
theorem Runs.ofFnM {n : ℕ} {fL : Fin n → StateT (Array Query) Id α} {f : Fin n → Id α}
    {P : Fin n → Call → Prop} (h : ∀ i, Runs (fL i) (f i).run (P i)) :
    Runs (Vector.ofFnM fL) (Vector.ofFnM f).run (fun c => ∃ i, P i c) := by
  induction n with
  | zero =>
    rw [Vector.ofFnM_zero, Vector.ofFnM_zero]
    exact (Runs.pure _).mono (fun _ ⟨i, _⟩ => i.elim0)
  | succ n ih =>
    rw [Vector.ofFnM_succ, Vector.ofFnM_succ]
    refine ((ih fun i => h i.castSucc).bind (h (Fin.last n)).bind_pure).mono ?_
    rintro c ⟨i, hc⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr hc
    | cast i => exact Or.inl ⟨i, hc⟩

/-- A chain with at least one step is its first step followed by the rest. -/
theorem chain_succ_left {m : Type → Type} [Monad m] (H : Hashes m) (S : Node) (p : Position)
    (i : ℕ) (X : Node) {a b : ℕ} (h : a < b) :
    chain H S p i X a b = H.F S (p.chainStep i a) X >>= fun v => chain H S p i v (a + 1) b := by
  simp only [chain]
  rw [show b - a = (b - (a + 1)) + 1 by omega, List.range'_succ, List.foldlM_cons]

/-- `subtree` above the leaves: the two subtrees, then the parent. -/
theorem subtree_succ {m : Type → Type} [Monad m] (leaf : ℕ → m Node)
    (parent : ℕ → ℕ → Node → Node → m Node) (x h i : ℕ) :
    subtree leaf parent x (h + 1) i =
      subtree leaf parent x h (2 * i) >>= fun l =>
      subtree leaf parent x h (2 * i + 1) >>= fun r =>
      parent (h + 1) i l.1 r.1 >>= fun node =>
      pure (node, if x / 2 ^ h % 2 = 0 then l.2.push r.1 else r.2.push l.1) := rfl

/-- `prunedSubtree` up to the built height is `subtree`. -/
theorem prunedSubtree_of_le {m : Type → Type} [Monad m] (leaf : ℕ → m Node)
    (parent : ℕ → ℕ → Node → Node → m Node) (sibling : ℕ → m Node) (built x : ℕ) {h : ℕ}
    (hle : h ≤ built) :
    prunedSubtree leaf parent sibling built x h = subtree leaf parent x h 0 := by
  cases h with
  | zero => rfl
  | succ h =>
    rw [prunedSubtree]
    split
    · rfl
    · contradiction

/-- `prunedSubtree` above the built height: the leftmost node below, the sibling, then the
parent. -/
theorem prunedSubtree_succ {m : Type → Type} [Monad m] (leaf : ℕ → m Node)
    (parent : ℕ → ℕ → Node → Node → m Node) (sibling : ℕ → m Node) (built x : ℕ) {h : ℕ}
    (hle : built ≤ h) :
    prunedSubtree leaf parent sibling built x (h + 1) =
      prunedSubtree leaf parent sibling built x h >>= fun l =>
      sibling h >>= fun r =>
      parent (h + 1) 0 l.1 r >>= fun node => pure (node, l.2.push r) := by
  rw [prunedSubtree]
  split
  · omega
  · rfl

end Combinators

/-! ## Chains -/

section Chains

variable (H : Hashes Id)

/-- A chain under logging evaluates F at each of its steps, on the value at that step. -/
theorem chain_runs (S : Node) (p : Position) (i : ℕ) (X : Node) (a b : ℕ) :
    Runs (chain H.logging S p i X a b) (chain H S p i X a b).run
      (fun c => ∃ s, a ≤ s ∧ s < b ∧ c = .F S (p.chainStep i s) (chain H S p i X a s).run) := by
  obtain ⟨n, hn⟩ : ∃ n, n = b - a := ⟨_, rfl⟩
  induction n generalizing a X with
  | zero =>
    have e : ∀ {m : Type → Type} [Monad m] (H' : Hashes m), chain H' S p i X a b = pure X := by
      intro m _ H'
      simp only [chain, ← hn, List.range'_zero, List.foldlM_nil]
    rw [e, e]
    exact (Runs.pure X).mono (fun c ⟨s, h₁, h₂, _⟩ => by omega)
  | succ n ih =>
    have hab : a < b := by omega
    rw [chain_succ_left H.logging S p i X hab, chain_succ_left H S p i X hab]
    refine ((F_runs H S (p.chainStep i a) X).bind (ih _ (a + 1) (by omega))).mono ?_
    rintro c ⟨s, h₁, h₂, rfl⟩
    rcases Nat.eq_or_lt_of_le h₁ with rfl | hlt
    · left
      have e : chain H S p i X a a = pure X := by
        simp only [chain, Nat.sub_self, List.range'_zero, List.foldlM_nil]
      rw [e]
      rfl
    · right
      refine ⟨s, hlt, h₂, ?_⟩
      rw [chain_succ_left H S p i X hlt]
      rfl

end Chains

/-! ## Merkle trees -/

section Trees

variable {leafL : ℕ → StateT (Array Query) Id Node} {leaf : ℕ → Id Node}
  {parentL : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node}
  {parent : ℕ → ℕ → Node → Node → Id Node}
  {siblingL : ℕ → StateT (Array Query) Id Node} {sibling : ℕ → Id Node}
  {PL : ℕ → Call → Prop} {PP : ℕ → ℕ → Node → Node → Call → Prop}

/-- `subtree` at height `h` and index `i` evaluates the calls of every leaf below that node, and
the call of every parent at or below it on the two nodes of the full tree that are its
children. A node at height `h'` and index `j` is below the node if `j / 2^(h − h') = i`. -/
theorem subtree_runs (hleaf : ∀ i, Runs (leafL i) (leaf i).run (PL i))
    (hparent : ∀ h i L R, Runs (parentL h i L R) (parent h i L R).run (PP h i L R))
    (x h i : ℕ) :
    Runs (subtree leafL parentL x h i) (subtree leaf parent x h i).run
      (fun c => (∃ j, j / 2 ^ h = i ∧ PL j c) ∨
        ∃ h' j, h' < h ∧ j / 2 ^ (h - (h' + 1)) = i ∧
          PP (h' + 1) j
            (L3.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h' (2 * j))
            (L3.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h'
              (2 * j + 1)) c) := by
  induction h generalizing i with
  | zero =>
    refine (hleaf i).bind_pure.mono ?_
    rintro c (⟨j, hj, hc⟩ | ⟨h', j, hlt, -⟩)
    · rw [Nat.pow_zero, Nat.div_one] at hj
      exact hj ▸ hc
    · omega
  | succ h ih =>
    rw [subtree_succ, subtree_succ]
    refine ((ih (2 * i)).bind ((ih (2 * i + 1)).bind (hparent (h + 1) i _ _).bind_pure)).mono ?_
    rintro c (⟨j, hj, hc⟩ | ⟨h', j, hlt, hj, hc⟩)
    · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hj
      have : j / 2 ^ h = 2 * i ∨ j / 2 ^ h = 2 * i + 1 := by omega
      rcases this with e | e
      · exact Or.inl (Or.inl ⟨j, e, hc⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨j, e, hc⟩))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · rw [show h + 1 - (h' + 1) = (h - (h' + 1)) + 1 by omega, Nat.pow_succ,
          ← Nat.div_div_eq_div_mul] at hj
        have : j / 2 ^ (h - (h' + 1)) = 2 * i ∨ j / 2 ^ (h - (h' + 1)) = 2 * i + 1 := by omega
        rcases this with e | e
        · exact Or.inl (Or.inr ⟨h', j, hlt', e, hc⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨h', j, hlt', e, hc⟩))
      · rw [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hj
        subst hj
        refine Or.inr (Or.inr ?_)
        rw [subtree_run_fst, subtree_run_fst]
        exact hc

/-- `prunedSubtree` evaluates the calls of the built leaves, the call of every parent of the
built slice, and above the slice the call of each leftmost parent on the leftmost node below it
and the sibling. -/
theorem prunedSubtree_runs (hleaf : ∀ i, Runs (leafL i) (leaf i).run (PL i))
    (hparent : ∀ h i L R, Runs (parentL h i L R) (parent h i L R).run (PP h i L R))
    (hsibling : ∀ h, Runs (siblingL h) (sibling h).run (fun _ => False)) (built x h : ℕ) :
    Runs (prunedSubtree leafL parentL siblingL built x h)
      (prunedSubtree leaf parent sibling built x h).run
      (fun c => (∃ j, j < 2 ^ min h built ∧ PL j c) ∨
        (∃ h' j, h' < min h built ∧ j < 2 ^ (min h built - (h' + 1)) ∧
          PP (h' + 1) j
            (L3.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h' (2 * j))
            (L3.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h'
              (2 * j + 1)) c) ∨
        ∃ h', built ≤ h' ∧ h' < h ∧
          PP (h' + 1) 0
            (L3P.spine (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run)
              (fun h => (sibling h).run) built h')
            (sibling h').run c) := by
  have low : ∀ h, h ≤ built → Runs (prunedSubtree leafL parentL siblingL built x h)
      (prunedSubtree leaf parent sibling built x h).run
      (fun c => (∃ j, j < 2 ^ min h built ∧ PL j c) ∨
        (∃ h' j, h' < min h built ∧ j < 2 ^ (min h built - (h' + 1)) ∧
          PP (h' + 1) j
            (L3.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h' (2 * j))
            (L3.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h'
              (2 * j + 1)) c) ∨
        ∃ h', built ≤ h' ∧ h' < h ∧
          PP (h' + 1) 0
            (L3P.spine (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run)
              (fun h => (sibling h).run) built h')
            (sibling h').run c) := by
    intro h hle
    rw [prunedSubtree_of_le _ _ _ _ _ hle, prunedSubtree_of_le _ _ _ _ _ hle,
      Nat.min_eq_left hle]
    refine (subtree_runs hleaf hparent x h 0).mono ?_
    rintro c (⟨j, hj, hc⟩ | ⟨h', j, hlt, hj, hc⟩ | ⟨h', h₁, h₂, -⟩)
    · exact Or.inl ⟨j, Nat.div_eq_of_lt hj, hc⟩
    · exact Or.inr ⟨h', j, hlt, Nat.div_eq_of_lt hj, hc⟩
    · omega
  induction h with
  | zero => exact low 0 (Nat.zero_le _)
  | succ h ih =>
    rcases Nat.lt_or_ge h built with hlt | hge
    · exact low (h + 1) hlt
    · rw [prunedSubtree_succ _ _ _ _ _ hge, prunedSubtree_succ _ _ _ _ _ hge,
        Nat.min_eq_right (Nat.le_succ_of_le hge)]
      rw [Nat.min_eq_right hge] at ih
      refine (ih.bind ((hsibling h).bind (hparent (h + 1) 0 _ _).bind_pure)).mono ?_
      rintro c (hc | hc | ⟨h', h₁, h₂, hc⟩)
      · exact Or.inl (Or.inl hc)
      · exact Or.inl (Or.inr (Or.inl hc))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h₂ with hlt' | rfl
        · exact Or.inl (Or.inr (Or.inr ⟨h', h₁, hlt', hc⟩))
        · refine Or.inr (Or.inr ?_)
          rw [prunedSubtree_run_fst]
          exact hc

end Trees

/-! ## Counter searches -/

/-- A search that returns a counter evaluates the calls of the attempt at that counter. -/
theorem searchFrom_runs {α : Type} {attemptL : UInt32 → StateT (Array Query) Id (Option α)}
    {attempt : UInt32 → Id (Option α)} {P : UInt32 → Call → Prop}
    (h : ∀ c, Runs (attemptL c) (attempt c).run (P c)) (fuel : ℕ) (start : UInt32) :
    Runs (searchFrom attemptL fuel start) (searchFrom attempt fuel start).run
      (fun q => ∃ c r, (searchFrom attempt fuel start).run = some (c, r) ∧ P c q) := by
  induction fuel generalizing start with
  | zero =>
    refine (Runs.pure none).mono ?_
    rintro q ⟨c, r, hc, -⟩
    cases hc
  | succ fuel ih =>
    cases hstart : (attempt start).run with
    | none =>
      have hv : (searchFrom attempt (fuel + 1) start).run =
          (searchFrom attempt fuel (start + 1)).run := by
        simp only [searchFrom, Id.run_bind]
        rw [hstart]
      rw [hv]
      exact (((h start).val hstart).bind (ih (start + 1))).mono (fun _ hq => Or.inr hq)
    | some r =>
      have hv : (searchFrom attempt (fuel + 1) start).run = some (start, r) := by
        simp only [searchFrom, Id.run_bind]
        rw [hstart]
        rfl
      rw [hv]
      refine Runs.mono (Runs.bind (Q := fun _ => False) ((h start).val hstart) ?_) ?_
      · exact Runs.pure _
      rintro q ⟨c, r', hc, hq⟩
      cases hc
      exact Or.inl hq

/-! ## One-time keys -/

section Structure

variable (H : Hashes Id) (k : Seeds)

/-- The calls of T and of the chain steps of the one-time key at `p`: its public key from the
honest chain ends, and every step of every chain on the honest value at that step. -/
def OtsCalls (p : Position) (c : Call) : Prop :=
  c = .T k.S p.otsPublicKey (Honest.chainEnds H k p).toArray ∨
    ∃ i : Fin 53, ∃ s, s < chainSteps ∧
      c = .F k.S (p.chainStep i s) (Honest.chainValue H k p i s)

/-- `otsChainValue` under logging evaluates the steps below the step it returns. -/
theorem otsChainValue_runs (p : Position) (i n : ℕ) :
    Runs (otsChainValue H.logging k p i n) (otsChainValue H k p i n).run
      (fun c => ∃ s, s < n ∧ c = .F k.S (p.chainStep i s) (Honest.chainValue H k p i s)) :=
  ((F_runs H k.S (p.otsSecret i) k.skSeed).bind (chain_runs H k.S p i _ 0 n)).mono
    (fun _ ⟨s, hs, hc⟩ => Or.inr ⟨s, Nat.zero_le s, hs, hc⟩)

/-- `otsLeaf` under logging evaluates the calls of the one-time key. -/
theorem otsLeaf_runs (p : Position) :
    Runs (Surface.Spec.otsLeaf H.logging k p) (Surface.Spec.otsLeaf H k p).run
      (OtsCalls H k p) := by
  refine ((Runs.ofFnM fun i : Fin 53 => otsChainValue_runs H k p i chainSteps).bind
    (T_runs H k.S p.otsPublicKey _)).mono ?_
  rintro c (rfl | ⟨i, s, hs, rfl⟩)
  · right
    show Call.T _ _ _ = Call.T _ _ _
    rw [Vector.idRun_ofFnM]
    rfl
  · exact Or.inl ⟨i, s, hs, rfl⟩

/-! ## Trees -/

/-- The built height of a layer is at most its height. -/
theorem builtHeight_le (mode : Mode) (ℓ : Fin 3) : builtHeight mode ℓ ≤ height ℓ := by
  cases mode <;> revert ℓ <;> decide

/-- Below the built height, an honest tree value is the node of the full tree over the one-time
public keys. -/
theorem treeNode_of_lt (p : Position) {h : ℕ} (hh : h < builtHeight k.mode p.layer) (i : ℕ) :
    Honest.treeNode H k p h i =
      L3.node (fun i => (Surface.Spec.otsLeaf H k { p with leaf := i.toUInt32 }).run)
        (fun h i L R => (treeParent H k.S p h i L R).run) h i :=
  L3P.prunedNode_of_le _ _ _ _ (Nat.le_of_lt hh) (Or.inr hh)

/-- The calls of the tree of `p` as `xmssTree` builds it: the calls of the one-time keys of the
built slice, H at every node of the built slice above the leaves, and above the slice H at the
leftmost node of each height, on the leftmost node below and the derived sibling. The payloads
are the honest values. For a custody key the built slice is the tree. -/
def TreeCalls (p : Position) (c : Call) : Prop :=
  (∃ j, j < 2 ^ builtHeight k.mode p.layer ∧ OtsCalls H k { p with leaf := j.toUInt32 } c) ∨
  (∃ h j, h < builtHeight k.mode p.layer ∧ j < 2 ^ (builtHeight k.mode p.layer - (h + 1)) ∧
    c = .H k.S (p.treeNode (h + 1) j) (Honest.treeNode H k p h (2 * j))
      (Honest.treeNode H k p h (2 * j + 1))) ∨
  ∃ h, builtHeight k.mode p.layer ≤ h ∧ h < height p.layer ∧
    c = .H k.S (p.treeNode (h + 1) 0) (Honest.treeNode H k p h 0) (Honest.treeNode H k p h 1)

/-- `xmssTree` under logging evaluates the calls of the tree, in either mode. -/
theorem xmssTree_runs (p : Position) :
    Runs (xmssTree H.logging k p) (xmssTree H k p).run (TreeCalls H k p) := by
  have h := prunedSubtree_runs
    (PL := fun j => OtsCalls H k { p with leaf := j.toUInt32 })
    (PP := fun h i L R c => c = .H k.S (p.treeNode h i) L R)
    (fun j => otsLeaf_runs H k { p with leaf := j.toUInt32 })
    (fun h i L R => H_runs H k.S (p.treeNode h i) L R)
    (fun h => sibling_runs H k.skPrf k.S (p.treeNode h 1))
    (builtHeight k.mode p.layer) p.leaf.toNat (height p.layer)
  rw [Nat.min_eq_right (builtHeight_le k.mode p.layer)] at h
  refine h.mono ?_
  rintro c (hc | ⟨h, j, hh, hj, rfl⟩ | ⟨h, h₁, h₂, rfl⟩)
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨h, j, hh, hj, congrArg₂ (Call.H k.S (p.treeNode (h + 1) j))
      (treeNode_of_lt H k p hh _) (treeNode_of_lt H k p hh _)⟩)
  · exact Or.inr (Or.inr ⟨h, h₁, h₂, congrArg₂ (Call.H k.S (p.treeNode (h + 1) 0))
      (L3P.prunedNode_zero _ _ _ _ _) (Honest.treeNode_one_of_le H k p h₁)⟩)

/-- `xmssRoot` under logging returns the root of the tree. -/
theorem xmssRoot_runs (layer : Fin 3) (tree : UInt32) :
    Runs (xmssRoot H.logging k layer tree) (xmssRoot H k layer tree).run (fun _ => False) :=
  ((xmssTree_runs H k { layer, tree, leaf := 0 }).map Prod.fst).mono (fun _ hc => False.elim hc)

/-! ## FORS -/

/-- The calls of the FORS instance at `p`: F at every leaf on the honest secret, H at every node
above the leaves on the honest children, and T on the eighteen honest roots. -/
def ForsCalls (p : Position) (c : Call) : Prop :=
  (∃ x, x < 18 * 2 ^ forsHeight ∧
    c = .F k.S (p.forsNode 0 x) (Honest.forsSecret H k p x)) ∨
  (∃ h i, h < forsHeight ∧ i < 18 * 2 ^ (forsHeight - (h + 1)) ∧
    c = .H k.S (p.forsNode (h + 1) i) (Honest.forsNode H k p h (2 * i))
      (Honest.forsNode H k p h (2 * i + 1))) ∨
  c = .T k.S p.forsRoots (Honest.forsRoots H k p).toArray

/-- A FORS leaf under logging evaluates F on the honest secret. -/
theorem forsLeaf_runs (p : Position) (x : ℕ) :
    Runs (forsSecret H.logging k p x >>= fun secret => forsLeaf H.logging k.S p x secret)
      (forsSecret H k p x >>= fun secret => forsLeaf H k.S p x secret).run
      (fun c => c = .F k.S (p.forsNode 0 x) (Honest.forsSecret H k p x)) :=
  ((F_runs H k.S (p.forsSecret x) k.skSeed).bind (F_runs H k.S (p.forsNode 0 x) _)).mono
    (fun _ hc => Or.inr hc)

/-- `forsTree` under logging evaluates F at the leaves and H at the nodes of tree `t`. -/
theorem forsTree_runs (p : Position) (t index : ℕ) :
    Runs (forsTree H.logging k p t index) (forsTree H k p t index).run
      (fun c =>
        (∃ x, x / 2 ^ forsHeight = t ∧
          c = .F k.S (p.forsNode 0 x) (Honest.forsSecret H k p x)) ∨
        ∃ h i, h < forsHeight ∧ i / 2 ^ (forsHeight - (h + 1)) = t ∧
          c = .H k.S (p.forsNode (h + 1) i) (Honest.forsNode H k p h (2 * i))
            (Honest.forsNode H k p h (2 * i + 1))) :=
  subtree_runs
    (PL := fun x c => c = .F k.S (p.forsNode 0 x) (Honest.forsSecret H k p x))
    (PP := fun h i L R c => c = .H k.S (p.forsNode h i) L R)
    (fun x => forsLeaf_runs H k p x) (fun h i L R => H_runs H k.S (p.forsNode h i) L R)
    index forsHeight t

/-- `forsSign` as a sequence of binds. -/
theorem forsSign_eq {m : Type → Type} [Monad m] (H : Hashes m) (k : Seeds) (p : Position)
    (indices : Vector ℕ 18) :
    forsSign H k p indices =
      Vector.ofFnM (fun t : Fin 18 =>
        forsTree H k p t indices[t] >>= fun tree =>
        forsSecret H k p (2 ^ forsHeight * t + indices[t]) >>= fun secret =>
        pure (tree.1, ({ secret, path := tree.2 } : ForsProof))) >>= fun trees =>
      forsPublicKey H k.S p (trees.map (·.1)) >>= fun publicKey =>
      pure (publicKey, trees.map (·.2)) := rfl

/-- `forsSign` under logging evaluates the calls of the FORS instance, whatever the indices. -/
theorem forsSign_runs (p : Position) (indices : Vector ℕ 18) :
    Runs (forsSign H.logging k p indices) (forsSign H k p indices).run (ForsCalls H k p) := by
  have htree : ∀ t : Fin 18, Runs
      (forsTree H.logging k p t indices[t] >>= fun tree =>
        forsSecret H.logging k p (2 ^ forsHeight * t + indices[t]) >>= fun secret =>
        pure (tree.1, ({ secret, path := tree.2 } : ForsProof)))
      (forsTree H k p t indices[t] >>= fun tree =>
        forsSecret H k p (2 ^ forsHeight * t + indices[t]) >>= fun secret =>
        pure (tree.1, ({ secret, path := tree.2 } : ForsProof)) :
          Id (Node × ForsProof)).run
      (fun c =>
        (∃ x, x / 2 ^ forsHeight = t.val ∧
          c = .F k.S (p.forsNode 0 x) (Honest.forsSecret H k p x)) ∨
        ∃ h i, h < forsHeight ∧ i / 2 ^ (forsHeight - (h + 1)) = t.val ∧
          c = .H k.S (p.forsNode (h + 1) i) (Honest.forsNode H k p h (2 * i))
            (Honest.forsNode H k p h (2 * i + 1))) := fun t =>
    ((forsTree_runs H k p t indices[t]).bind
      (F_runs H k.S (p.forsSecret (2 ^ forsHeight * t + indices[t])) k.skSeed).bind_pure).mono
      (fun _ hc => Or.inl hc)
  rw [forsSign_eq, forsSign_eq]
  refine ((Runs.ofFnM htree).bind (T_runs H k.S p.forsRoots _).bind_pure).mono ?_
  rintro c (⟨x, hx, rfl⟩ | ⟨h, i, hh, hi, rfl⟩ | rfl)
  · exact Or.inl ⟨⟨x / 2 ^ forsHeight, Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hx)⟩,
      Or.inl ⟨x, rfl, rfl⟩⟩
  · exact Or.inl ⟨⟨i / 2 ^ (forsHeight - (h + 1)),
      Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hi)⟩, Or.inr ⟨h, i, hh, rfl, rfl⟩⟩
  · right
    show Call.T _ _ _ = Call.T _ _ _
    simp only [Vector.idRun_ofFnM, Vector.map_ofFn, Function.comp_def, Id.run_bind, Id.run_pure,
      Honest.forsTree_run_fst]
    rfl

/-! ## Signed nodes and counter searches -/

/-- `signedNode` under logging returns the node that the honest one-time key signs. -/
theorem signedNode_runs (p : Position) :
    Runs (signedNode H.logging k p) (Honest.signedNode H k p) (fun _ => False) := by
  obtain ⟨layer, tree, leaf⟩ := p
  match layer with
  | 0 => exact ((forsSign_runs H k _ _).map Prod.fst).mono (fun _ hc => False.elim hc)
  | 1 => exact xmssRoot_runs H k 0 _
  | 2 => exact xmssRoot_runs H k 1 _

/-- The search of a one-time key under logging evaluates the digit hash at the counter it
returns. -/
theorem otsCounter_runs (S : Node) (p : Position) (V : Node) :
    Runs (otsCounter H.logging S p V) (otsCounter H S p V).run
      (fun q => ∃ c d, (otsCounter H S p V).run = some (c, d) ∧ q = .G S p.digitHash V c) :=
  searchFrom_runs (P := fun c q => q = .G S p.digitHash V c)
    (fun c => (G_runs H S p.digitHash V c).bind_pure) (2 ^ 32) 0

/-! ## The honest structure -/

/-- The calls of the honest structure on the path of `J`: the calls of the FORS instance at `J`
and, at each layer, the calls of the tree and the digit hash at the counter that the search of
the one-time key on the path returns. -/
def StructureCalls (J : UInt32) (c : Call) : Prop :=
  ForsCalls H k (pathPos J 0) c ∨
  ∃ ℓ : Fin 3, TreeCalls H k (pathPos J ℓ) c ∨
    ∃ counter d, Honest.counter H k (pathPos J ℓ) = some (counter, d) ∧
      c = .G k.S (pathPos J ℓ).digitHash (Honest.signedNode H k (pathPos J ℓ)) counter

/-- `structureAt` under logging evaluates the calls of the honest structure, in either mode. -/
theorem structureAt_runs (J : UInt32) :
    Runs (structureAt H.logging k J) () (StructureCalls H k J) := by
  refine ((forsSign_runs H k (pathPos J 0) _).bind
    ((xmssTree_runs H k (pathPos J 0)).bind ((signedNode_runs H k (pathPos J 0)).bind
    ((otsCounter_runs H k.S (pathPos J 0) _).bind
    ((xmssTree_runs H k (pathPos J 1)).bind ((signedNode_runs H k (pathPos J 1)).bind
    ((otsCounter_runs H k.S (pathPos J 1) _).bind
    ((xmssTree_runs H k (pathPos J 2)).bind ((signedNode_runs H k (pathPos J 2)).bind
    (otsCounter_runs H k.S (pathPos J 2) _).bind_pure))))))))).mono ?_
  rintro c (hc | ⟨ℓ, hc | hc⟩)
  · exact Or.inl hc
  · match ℓ with
    | 0 => exact Or.inr (Or.inl hc)
    | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))
    | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))))
  · match ℓ with
    | 0 => exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
    | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))))
    | 2 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))))))

end Structure

/-- Setting the leaf of a position to the leaf it has gives the position. -/
theorem position_with_leaf (p : Position) : { p with leaf := p.leaf.toNat.toUInt32 } = p := by
  cases p
  simp

end HonestTrace

/-! ## The calls on the path are evaluated -/

open HonestTrace

/-- **The honest calls on a path of built leaves are evaluated**, in either mode. If the leaf of
every position on the path of `J` is in the slice that the key builds, every call of `PathCall`
is among the evaluations of the honest structure at `J`. Every position that a key accepts for
signing has this property. -/
theorem path_evaluated_of_built (H : Hashes Id) (k : Seeds) (J : UInt32)
    (hbuilt : ∀ ℓ : Fin 3, (pathPos J ℓ).leaf.toNat < 2 ^ builtHeight k.mode ℓ)
    {c : Call} (hc : PathCall H k J c) :
    Evaluated (trace (structureAt H.logging k J)) c := by
  apply (structureAt_runs H k J).evaluated
  have hl := pathPos_layer J
  cases hc with
  | tree ℓ j hj =>
    refine Or.inr ⟨ℓ, Or.inl ?_⟩
    have hb := hbuilt ℓ
    rcases Nat.lt_or_ge j (builtHeight k.mode ℓ) with hlt | hge
    · refine Or.inr (Or.inl ⟨j, _, by rw [hl]; exact hlt, ?_, rfl⟩)
      rw [hl]
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add,
        show j + 1 + (builtHeight k.mode ℓ - (j + 1)) = builtHeight k.mode ℓ by omega]
      exact hb
    · have h0 : (pathPos J ℓ).leaf.toNat / 2 ^ (j + 1) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ_of_le hge)))
      rw [h0]
      exact Or.inr (Or.inr ⟨j, by rw [hl]; exact hge, by rw [hl]; exact hj, rfl⟩)
  | otsKey ℓ =>
    refine Or.inr ⟨ℓ, Or.inl (Or.inl ⟨(pathPos J ℓ).leaf.toNat, by rw [hl]; exact hbuilt ℓ, ?_⟩)⟩
    rw [position_with_leaf]
    exact Or.inl rfl
  | chain ℓ i s hs =>
    refine Or.inr ⟨ℓ, Or.inl (Or.inl ⟨(pathPos J ℓ).leaf.toNat, by rw [hl]; exact hbuilt ℓ, ?_⟩)⟩
    rw [position_with_leaf]
    exact Or.inr ⟨i, s, hs, rfl⟩
  | forsTree j i hj hi => exact Or.inl (Or.inr (Or.inl ⟨j, i, hj, hi, rfl⟩))
  | forsLeaf x hx => exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
  | forsRoots => exact Or.inl (Or.inr (Or.inr rfl))

/-- **The honest calls on a path are evaluated.** For a custody key, every call of `PathCall` at
the position `J` is among the evaluations of the honest structure at `J`. -/
theorem path_evaluated (H : Hashes Id) (k : Seeds) (hmode : k.mode = .custody) (J : UInt32)
    {c : Call} (hc : PathCall H k J c) :
    Evaluated (trace (structureAt H.logging k J)) c := by
  refine path_evaluated_of_built H k J (fun ℓ => ?_) hc
  have h := pathPos_leaf_lt J ℓ
  rw [pathPos_layer] at h
  rw [hmode]
  exact h

/-- The accepted honest digit-hash call of each one-time key on the path is evaluated: the
search of the one-time key at layer `ℓ` evaluates the digit hash of the node it signs at the
counter it returns. This holds in either mode. -/
theorem digit_evaluated (H : Hashes Id) (k : Seeds) (J : UInt32) (ℓ : Fin 3)
    {c : UInt32} {d : Vector ℕ 53} (h : Honest.counter H k (pathPos J ℓ) = some (c, d)) :
    Evaluated (trace (structureAt H.logging k J))
      (.G k.S (pathPos J ℓ).digitHash (Honest.signedNode H k (pathPos J ℓ)) c) :=
  (structureAt_runs H k J).evaluated (Or.inr ⟨ℓ, Or.inr ⟨c, d, h, rfl⟩⟩)

end Bonsai
