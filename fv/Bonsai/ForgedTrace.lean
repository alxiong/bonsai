import Bonsai.Calls

/-!
# Forged calls are evaluated

Every forged call that the collision events name is among the evaluations that verification
makes with the logging hashes, for an arbitrary hash family `H : Hashes Id`. There is no oracle
and no probability.

Plan: fv/plans/proof-direct.md (organization in Lean: forged calls are evaluated)

The auxiliary definitions and lemmas are in the namespace `Bonsai.ForgedTrace`.

- `Logs x a C`: from every log, the computation `x` over the logging hashes returns `a` and
  appends evaluations that include the point of every call of `C`. `Logs.pure`, `Logs.bind`,
  `Logs.map`, `Logs.mono`, `logs_ofFnM` and `logs_foldPath` compose such statements.
  `Logs.bind_run` and `Logs.bind_option_run` compose them beside the same computation over the
  plain hashes. `Logs.evaluated` and `Logs.run_fst` give the trace and the value.
- `logs_F`, `logs_G`, `logs_H`, `logs_T`, `logs_I`, `logs_D` are the statements for the calls,
  and `logs_chain`, `logs_messageDigest`, `logs_forsPublicKeyFromSig`, `logs_xmssRootFromSig`
  and `logs_verifySignature` the statements for the functions of verification. In each, the
  value is the value of the same function over the plain hashes `H`.
- `ForsCall`, `LayerCall` and `VerifyCall` are the calls of the FORS part, of one layer and of
  `verifySignature`. A layer evaluates its digit hash, and its other calls when the digit hash
  qualifies. Verification reaches a layer when every layer below it accepts (`Accepts`).
- `forged_evaluated` and `forged_digit_evaluated` are the statements for a verifying signature,
  and `trace_verify` is the step from `verify` on bytes to `verifySignature`.
-/

namespace Bonsai

open Surface.Spec Roadmap

namespace ForgedTrace

/-! ## Logged runs -/

section Logs

variable {α β : Type}

/-- From every log, the computation `x` returns `a` and appends evaluations that include every
call of `C`. -/
def Logs (x : StateT (Array Query) Id α) (a : α) (C : Call → Prop) : Prop :=
  ∃ ext : Array Query, (∀ log, x.run log = pure (a, log ++ ext)) ∧ ∀ c, C c → Evaluated ext c

/-- An evaluation among `ext` is among `ext ++ ext'`. -/
theorem evaluated_append_left {ext : Array Query} {c : Call} (h : Evaluated ext c)
    (ext' : Array Query) : Evaluated (ext ++ ext') c := by
  obtain ⟨q, hq, hp⟩ := h
  exact ⟨q, Array.mem_append_left _ hq, hp⟩

/-- An evaluation among `ext'` is among `ext ++ ext'`. -/
theorem evaluated_append_right {ext' : Array Query} {c : Call} (ext : Array Query)
    (h : Evaluated ext' c) : Evaluated (ext ++ ext') c := by
  obtain ⟨q, hq, hp⟩ := h
  exact ⟨q, Array.mem_append_right _ hq, hp⟩

/-- A computation that returns `a` makes no evaluation. -/
theorem Logs.pure (a : α) : Logs (Pure.pure a) a fun _ => False :=
  ⟨#[], fun log => by simp, fun _ h => h.elim⟩

/-- A logged run names any smaller set of calls. -/
theorem Logs.mono {x : StateT (Array Query) Id α} {a : α} {C C' : Call → Prop}
    (h : Logs x a C) (hC : ∀ c, C' c → C c) : Logs x a C' := by
  obtain ⟨ext, hrun, hext⟩ := h
  exact ⟨ext, hrun, fun c hc => hext c (hC c hc)⟩

/-- A computation that returns `a` names no call. -/
theorem Logs.pure' (a : α) (C : Call → Prop) (hC : ∀ c, ¬ C c) : Logs (Pure.pure a) a C :=
  (Logs.pure a).mono hC

/-- The calls of a sequence are the calls of its two parts. -/
theorem Logs.bind {x : StateT (Array Query) Id α} {f : α → StateT (Array Query) Id β} {a : α}
    {b : β} {C C' : Call → Prop} (hx : Logs x a C) (hf : Logs (f a) b C') :
    Logs (x >>= f) b fun c => C c ∨ C' c := by
  obtain ⟨ext, hrun, hext⟩ := hx
  obtain ⟨ext', hrun', hext'⟩ := hf
  refine ⟨ext ++ ext', fun log => ?_, ?_⟩
  · rw [StateT.run_bind, hrun, pure_bind, hrun', Array.append_assoc]
  · rintro c (hc | hc)
    · exact evaluated_append_left (hext c hc) ext'
    · exact evaluated_append_right ext (hext' c hc)

/-- A function applied to the result makes no evaluation. -/
theorem Logs.map {x : StateT (Array Query) Id α} {a : α} {C : Call → Prop} (f : α → β)
    (hx : Logs x a C) : Logs (f <$> x) (f a) C := by
  obtain ⟨ext, hrun, hext⟩ := hx
  exact ⟨ext, fun log => by rw [StateT.run_map, hrun, map_pure], hext⟩

/-- The value of a logged run. -/
theorem Logs.run_fst {x : StateT (Array Query) Id α} {a : α} {C : Call → Prop} (h : Logs x a C)
    (log : Array Query) : (x.run log).run.1 = a := by
  obtain ⟨ext, hrun, -⟩ := h
  rw [hrun]
  rfl

/-- The calls of a logged run are evaluated in its trace. -/
theorem Logs.evaluated {x : StateT (Array Query) Id α} {a : α} {C : Call → Prop} (h : Logs x a C)
    {c : Call} (hc : C c) : Evaluated (trace x) c := by
  obtain ⟨ext, hrun, hext⟩ := h
  have htrace : trace x = ext := by
    rw [trace, hrun]
    exact Array.empty_append
  rw [htrace]
  exact hext c hc

/-- A sequence over the logging hashes beside the same sequence over the plain hashes: the first
part returns the value `a` of the plain first part, and the rest runs from `a` on both sides. -/
theorem Logs.bind_run {x : StateT (Array Query) Id α} {x₀ : Id α}
    {f : α → StateT (Array Query) Id β} {f₀ : α → Id β} {a : α} {C C' : Call → Prop}
    (hx : Logs x a C) (ha : x₀.run = a) (hf : Logs (f a) (f₀ a).run C') :
    Logs (x >>= f) (x₀ >>= f₀).run fun c => C c ∨ C' c := by
  subst ha
  exact Logs.bind hx hf

/-- A sequence whose rest depends on an optional result, beside the same sequence over the
plain hashes. The rest makes no call of interest after `none`, and the calls `C' a` after
`some a`. -/
theorem Logs.bind_option_run {x : StateT (Array Query) Id (Option α)} {x₀ : Id (Option α)}
    {k : Option α → StateT (Array Query) Id β} {k₀ : Option α → Id β} {o : Option α}
    {C : Call → Prop} {C' : α → Call → Prop} (hx : Logs x o C) (ho : x₀.run = o)
    (hnone : Logs (k none) (k₀ none).run fun _ => False)
    (hsome : ∀ a, Logs (k (some a)) (k₀ (some a)).run (C' a)) :
    Logs (x >>= k) (x₀ >>= k₀).run fun c => C c ∨ ∃ a, o = some a ∧ C' a c := by
  subst ho
  have hv : (x₀ >>= k₀).run = (k₀ x₀.run).run := rfl
  rw [hv]
  cases ho : x₀.run with
  | none =>
    rw [ho] at hx
    refine Logs.mono (Logs.bind hx hnone) ?_
    rintro c (hc | ⟨a, ha, -⟩)
    · exact Or.inl hc
    · cases ha
  | some a =>
    rw [ho] at hx
    refine Logs.mono (Logs.bind hx (hsome a)) ?_
    rintro c (hc | ⟨a', ha, hc⟩)
    · exact Or.inl hc
    · cases ha
      exact Or.inr hc

/-- The calls of `Vector.ofFnM` are the calls of its components. -/
theorem logs_ofFnM {n : ℕ} {f : Fin n → StateT (Array Query) Id α} {g : Fin n → α}
    {C : Fin n → Call → Prop} (h : ∀ i, Logs (f i) (g i) (C i)) :
    Logs (Vector.ofFnM f) (Vector.ofFn g) fun c => ∃ i, C i c := by
  induction n with
  | zero =>
    rw [Vector.ofFnM_zero]
    exact (Vector.eq_empty (xs := Vector.ofFn g)) ▸ Logs.pure' _ _ fun c ⟨i, _⟩ => i.elim0
  | succ n ih =>
    rw [Vector.ofFnM_succ, Vector.ofFn_succ]
    have hlast : Logs
        (f (Fin.last n) >>= fun a => Pure.pure ((Vector.ofFn fun i => g i.castSucc).push a))
        ((Vector.ofFn fun i => g i.castSucc).push (g (Fin.last n)))
        fun c => C (Fin.last n) c ∨ False := Logs.bind (h (Fin.last n)) (Logs.pure _)
    refine Logs.mono (Logs.bind (ih fun i => h i.castSucc) hlast) ?_
    rintro c ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr (Or.inl hi)
    | cast i => exact Or.inl ⟨i, hi⟩

end Logs

/-! ## The calls under the logging hashes -/

section Calls

variable (H : Hashes Id)

/-- An evaluation of a logging primitive returns the value of the primitive and appends the
evaluation to the log. -/
theorem logging_query_run (point : Point) (log : Array Query) :
    (H.logging.query point).run log =
      pure ((H.query point).run, log.push ⟨point, (H.query point).run⟩) := by
  cases point <;> rfl

/-- An evaluation of a logging primitive is logged. -/
theorem logs_query (point : Point) :
    Logs (H.logging.query point) (H.query point).run fun c => c.point = point := by
  refine ⟨#[⟨point, (H.query point).run⟩], fun log => ?_, fun c hc => ?_⟩
  · rw [logging_query_run, Array.push_eq_append]
  · exact ⟨⟨point, (H.query point).run⟩, by simp, hc.symm⟩

/-- The logging F returns the value of F and logs its call. -/
theorem logs_F (S : Node) (A : Address) (X : Node) :
    Logs (H.logging.F S A X) (H.F S A X).run (· = .F S A X) :=
  (logs_query H _).mono fun _ hc => congrArg Call.point hc

/-- The logging G returns the value of G and logs its call. -/
theorem logs_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    Logs (H.logging.G S A V c) (H.G S A V c).run (· = .G S A V c) :=
  (logs_query H _).mono fun _ hc => congrArg Call.point hc

/-- The logging H returns the value of H and logs its call. -/
theorem logs_H (S : Node) (A : Address) (L R : Node) :
    Logs (H.logging.H S A L R) (H.H S A L R).run (· = .H S A L R) :=
  (logs_query H _).mono fun _ hc => congrArg Call.point hc

/-- The logging T returns the value of T and logs its call. -/
theorem logs_T (S : Node) (A : Address) (X : Array Node) :
    Logs (H.logging.T S A X) (H.T S A X).run (· = .T S A X) :=
  ((logs_query H _).map first20).mono fun _ hc => congrArg Call.point hc

/-- The logging I returns the value of I and logs its call. -/
theorem logs_I (R : Node) (pk : PublicKey) (M : Bytes) :
    Logs (H.logging.I R pk M) (H.I R pk M).run (· = .I R pk M) :=
  (logs_query H _).mono fun _ hc => congrArg Call.point hc

/-- The logging D returns the value of D and logs its call. -/
theorem logs_D (R S : Node) (digestI : Vector UInt8 64) :
    Logs (H.logging.D R S digestI) (H.D R S digestI).run (· = .D R S digestI) :=
  (logs_query H _).mono fun _ hc => congrArg Call.point hc

end Calls

/-! ## Chains and paths -/

section Blocks

/-- The last step of a chain, in any lawful monad. -/
theorem chain_succ_bind {m : Type → Type} [Monad m] [LawfulMonad m] (H : Hashes m) (S : Node)
    (p : Position) (i : ℕ) (X : Node) {a b : ℕ} (hab : a ≤ b) :
    chain H S p i X a (b + 1) = chain H S p i X a b >>= fun v => H.F S (p.chainStep i b) v := by
  have h1 : b + 1 - a = (b - a) + 1 := by omega
  have h2 : a + (b - a) = b := by omega
  simp [chain, h1, List.range'_concat, h2, List.foldlM_append]

/-- A chain with no steps returns its start value, in any monad. -/
theorem chain_eq_pure {m : Type → Type} [Monad m] (H : Hashes m) (S : Node) (p : Position)
    (i : ℕ) (X : Node) {a b : ℕ} (hba : b ≤ a) : chain H S p i X a b = pure X := by
  simp [chain, Nat.sub_eq_zero_of_le hba]

variable (H : Hashes Id)

/-- The logging chain returns the value of the chain and logs the F call of each of its steps,
with the chain value at that step as input. -/
theorem logs_chain (S : Node) (p : Position) (i : ℕ) (X : Node) (a b : ℕ) :
    Logs (chain H.logging S p i X a b) (chain H S p i X a b).run fun c =>
      ∃ s, a ≤ s ∧ s < b ∧ c = .F S (p.chainStep i s) (chain H S p i X a s).run := by
  induction b with
  | zero =>
    rw [chain_eq_pure H.logging S p i X (Nat.zero_le a), chain_eq_pure H S p i X (Nat.zero_le a)]
    exact Logs.pure' _ _ fun c ⟨s, _, hs, _⟩ => by omega
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [chain_succ_bind H.logging S p i X hab, chain_succ_bind H S p i X hab]
      refine Logs.mono (Logs.bind ih (logs_F H S (p.chainStep i b) _)) ?_
      rintro c ⟨s, has, hsb, rfl⟩
      by_cases hs : s = b
      · subst hs
        exact Or.inr rfl
      · exact Or.inl ⟨s, has, by omega, rfl⟩
    · rw [chain_eq_pure H.logging S p i X (by omega : b + 1 ≤ a),
        chain_eq_pure H S p i X (by omega : b + 1 ≤ a)]
      exact Logs.pure' _ _ fun c ⟨s, _, _, _⟩ => by omega

/-- The logging fold of a path returns the fold of L3 and logs the call of the parent function
at each level, with the children that the fold computes there. -/
theorem logs_foldPath {parent : ℕ → ℕ → Node → Node → StateT (Array Query) Id Node}
    {parentFn : ℕ → ℕ → Node → Node → Node} {call : ℕ → ℕ → Node → Node → Call}
    (hparent : ∀ h i L R, Logs (parent h i L R) (parentFn h i L R) (· = call h i L R))
    (h i : ℕ) (x : Node) (path : List Node) :
    Logs (foldPath parent h i x path) (L3.fold parentFn h i x path) fun c =>
      ∃ (j : ℕ) (hj : j < path.length), c = call (h + j + 1) (i / 2 ^ (j + 1))
        (L3.children (i / 2 ^ j) (L3.nodeAt parentFn h i x path j) path[j]).1
        (L3.children (i / 2 ^ j) (L3.nodeAt parentFn h i x path j) path[j]).2 := by
  induction path generalizing h i x with
  | nil => exact Logs.pure' _ _ fun c ⟨j, hj, _⟩ => by simp at hj
  | cons s rest ih =>
    have hstep : Logs
        (if i % 2 = 0 then parent (h + 1) (i / 2) x s else parent (h + 1) (i / 2) s x)
        (parentFn (h + 1) (i / 2) (L3.children i x s).1 (L3.children i x s).2)
        (· = call (h + 1) (i / 2) (L3.children i x s).1 (L3.children i x s).2) := by
      unfold L3.children
      split <;> exact hparent _ _ _ _
    have hfold : foldPath parent h i x (s :: rest) =
        (if i % 2 = 0 then parent (h + 1) (i / 2) x s else parent (h + 1) (i / 2) s x) >>=
          fun above => foldPath parent (h + 1) (i / 2) above rest := by
      rw [foldPath]
      split <;> rfl
    rw [hfold, L3.fold_cons]
    refine Logs.mono (Logs.bind hstep (ih (h + 1) (i / 2) _)) ?_
    rintro c ⟨j, hj, rfl⟩
    cases j with
    | zero => exact Or.inl (by simp)
    | succ j =>
      refine Or.inr ⟨j, by simpa using hj, ?_⟩
      have e1 : h + (j + 1) + 1 = h + 1 + j + 1 := by omega
      have e2 : ∀ n, i / 2 ^ (n + 1) = i / 2 / 2 ^ n := fun n => by
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [e1, e2 (j + 1), e2 j]
      rfl

end Blocks

/-! ## The FORS part -/

section Fors

variable (H : Hashes Id) (S : Node) (p : Position) (indices : Vector ℕ 18)
  (proofs : Vector ForsProof 18)

/-- The calls of F, H and T that `forsPublicKeyFromSig` makes: in each tree the leaf of the
secret and the nodes on its path, and the public key of the eighteen roots. -/
inductive ForsCall : Call → Prop
  | leaf (t : Fin 18) :
    ForsCall (.F S (p.forsNode 0 (forsIndex indices t)) proofs[t].secret)
  | tree (t : Fin 18) (j : Fin forsHeight) :
    ForsCall (.H S (p.forsNode (j + 1) (forsIndex indices t / 2 ^ (j.val + 1)))
      (Forged.forsChildren H S p indices proofs t j).1
      (Forged.forsChildren H S p indices proofs t j).2)
  | roots : ForsCall (.T S p.forsRoots (Forged.forsRoots H S p indices proofs).toArray)

/-- The logging `forsRootFromProof` returns the FORS root of `Bonsai.Forged` and logs the leaf
call and the node calls of tree `t`. -/
theorem logs_forsRootFromProof (t : Fin 18) :
    Logs (forsRootFromProof H.logging S p t indices[t] proofs[t])
      (Forged.forsNode H S p indices proofs t forsHeight) fun c =>
        c = .F S (p.forsNode 0 (forsIndex indices t)) proofs[t].secret ∨
        ∃ j : Fin forsHeight,
          c = .H S (p.forsNode (j + 1) (forsIndex indices t / 2 ^ (j.val + 1)))
            (Forged.forsChildren H S p indices proofs t j).1
            (Forged.forsChildren H S p indices proofs t j).2 := by
  have hpath := logs_foldPath (parent := forsParent H.logging S p)
    (parentFn := forsParentFn H S p) (call := fun h i L R => .H S (p.forsNode h i) L R)
    (fun h i L R => logs_H H S (p.forsNode h i) L R) 0 (forsIndex indices t)
    (Forged.forsLeaf H S p indices proofs t) proofs[t].path.toList
  rw [Forged.forsNode_height]
  unfold forsRootFromProof forsLeaf
  refine Logs.mono (Logs.bind (logs_F H S (p.forsNode 0 (forsIndex indices t)) proofs[t].secret)
    hpath) ?_
  rintro c (rfl | ⟨j, rfl⟩)
  · exact Or.inl rfl
  · refine Or.inr ⟨j, by simp, ?_⟩
    simp [Forged.forsChildren, Forged.forsNode]

/-- The logging `forsPublicKeyFromSig` returns the FORS public key of `Bonsai.Forged` and logs
the calls of `ForsCall`. -/
theorem logs_forsPublicKeyFromSig :
    Logs (forsPublicKeyFromSig H.logging S p indices proofs) (Forged.forsPk H S p indices proofs)
      (ForsCall H S p indices proofs) := by
  unfold forsPublicKeyFromSig forsPublicKey
  refine Logs.mono (Logs.bind
    (logs_ofFnM fun t => logs_forsRootFromProof H S p indices proofs t)
    (logs_T H S p.forsRoots _)) ?_
  intro c hc
  cases hc with
  | leaf t => exact Or.inl ⟨t, Or.inl rfl⟩
  | tree t j => exact Or.inl ⟨t, Or.inr ⟨j, rfl⟩⟩
  | roots => exact Or.inr rfl

end Fors

/-! ## One layer -/

section Layer

variable (H : Hashes Id) (S : Node) (p : Position) (V : Node)

/-- The calls of G, F, T and H that `xmssRootFromSig` makes for one layer: the digit hash, and
when the digit hash qualifies the chain steps from each digit, the one-time public key and the
tree nodes on the path. -/
inductive LayerCall {h : ℕ} (sig : XmssSig h) : Call → Prop
  | digit : LayerCall sig (.G S p.digitHash V sig.counter)
  | chain (accepts : qualifies (Forged.digitHash H S p V sig) = true) (i : Fin 53) (s : ℕ)
    (ge : Forged.digit H S p V sig i ≤ s) (lt : s < chainSteps) :
    LayerCall sig (.F S (p.chainStep i s) (Forged.chainValue H S p V sig i s))
  | otsKey (accepts : qualifies (Forged.digitHash H S p V sig) = true) :
    LayerCall sig (.T S p.otsPublicKey (Forged.chainEnds H S p V sig).toArray)
  | tree (accepts : qualifies (Forged.digitHash H S p V sig) = true) (j : Fin h) :
    LayerCall sig (.H S (p.treeNode (j + 1) (p.leaf.toNat / 2 ^ (j.val + 1)))
      (Forged.treeChildren H S p V sig j).1 (Forged.treeChildren H S p V sig j).2)

/-- The logging chains and the logging one-time public key of a layer return the one-time
public key of `Bonsai.Forged` and log the chain steps from each digit and the public key. -/
theorem logs_otsEnds {h : ℕ} (sig : XmssSig h) :
    Logs
      (do
        let ends ← Vector.ofFnM fun i : Fin 53 =>
          chain H.logging S p i sig.chains[i] (Forged.digit H S p V sig i) chainSteps
        some <$> otsPublicKey H.logging S p ends)
      (some (Forged.otsLeaf H S p V sig)) fun c =>
        c = .T S p.otsPublicKey (Forged.chainEnds H S p V sig).toArray ∨
        ∃ (i : Fin 53) (s : ℕ), Forged.digit H S p V sig i ≤ s ∧ s < chainSteps ∧
          c = .F S (p.chainStep i s) (Forged.chainValue H S p V sig i s) := by
  unfold otsPublicKey
  refine Logs.mono (Logs.bind
    (logs_ofFnM fun i : Fin 53 =>
      logs_chain H S p i sig.chains[i] (Forged.digit H S p V sig i) chainSteps)
    (Logs.map some (logs_T H S p.otsPublicKey _))) ?_
  rintro c (rfl | ⟨i, s, ge, lt, rfl⟩)
  · exact Or.inr rfl
  · exact Or.inl ⟨i, s, ge, lt, rfl⟩

/-- The logging `otsPublicKeyFromSig` returns the one-time public key of `Bonsai.Forged` when
the digit hash qualifies, and logs the digit hash and then the chain steps and the public
key. -/
theorem logs_otsPublicKeyFromSig {h : ℕ} (sig : XmssSig h) :
    Logs (otsPublicKeyFromSig H.logging S p V sig.counter sig.chains)
      (if qualifies (Forged.digitHash H S p V sig) then some (Forged.otsLeaf H S p V sig)
        else none) fun c =>
        c = .G S p.digitHash V sig.counter ∨
        (qualifies (Forged.digitHash H S p V sig) = true ∧
          (c = .T S p.otsPublicKey (Forged.chainEnds H S p V sig).toArray ∨
          ∃ (i : Fin 53) (s : ℕ), Forged.digit H S p V sig i ≤ s ∧ s < chainSteps ∧
            c = .F S (p.chainStep i s) (Forged.chainValue H S p V sig i s))) := by
  unfold otsPublicKeyFromSig digitHash
  have hG := logs_G H S p.digitHash V sig.counter
  by_cases hq : qualifies (Forged.digitHash H S p V sig) = true
  · have hq' : qualifies (H.G S p.digitHash V sig.counter).run = true := hq
    rw [ite_eq_left hq]
    refine Logs.mono (Logs.bind hG (by
      simp only [hq', ↓reduceIte]
      exact logs_otsEnds H S p V sig)) ?_
    rintro c (rfl | ⟨-, hc⟩)
    · exact Or.inl rfl
    · exact Or.inr hc
  · have hq' : ¬ qualifies (H.G S p.digitHash V sig.counter).run = true := hq
    rw [ite_eq_right hq]
    refine Logs.mono (Logs.bind hG (by
      simp only [hq']
      exact Logs.pure none)) ?_
    rintro c (rfl | ⟨hc, -⟩)
    · exact Or.inl rfl
    · exact absurd hc hq

/-- The logging `xmssRootFromSig` returns the root of `Bonsai.Forged` when the digit hash
qualifies, and logs the calls of `LayerCall`. -/
theorem logs_xmssRootFromSig (sig : XmssSig (height p.layer)) :
    Logs (xmssRootFromSig H.logging S p V sig)
      (if qualifies (Forged.digitHash H S p V sig) then some (Forged.root H S p V sig) else none)
      (LayerCall H S p V sig) := by
  have hots := logs_otsPublicKeyFromSig H S p V sig
  unfold xmssRootFromSig
  by_cases hq : qualifies (Forged.digitHash H S p V sig) = true
  · have hpath := logs_foldPath (parent := treeParent H.logging S p)
      (parentFn := treeParentFn H S p) (call := fun h i L R => .H S (p.treeNode h i) L R)
      (fun h i L R => logs_H H S (p.treeNode h i) L R) 0 p.leaf.toNat
      (Forged.otsLeaf H S p V sig) sig.path.toList
    rw [ite_eq_left hq] at hots ⊢
    rw [Forged.root_eq_fold]
    refine Logs.mono (Logs.bind hots (Logs.map some hpath)) ?_
    intro c hc
    cases hc with
    | digit => exact Or.inl (Or.inl rfl)
    | chain _ i s ge lt => exact Or.inl (Or.inr ⟨hq, Or.inr ⟨i, s, ge, lt, rfl⟩⟩)
    | otsKey _ => exact Or.inl (Or.inr ⟨hq, Or.inl rfl⟩)
    | tree _ j =>
      refine Or.inr ⟨j, by simp, ?_⟩
      simp [Forged.treeChildren, Forged.treeNode]
  · rw [ite_eq_right hq] at hots ⊢
    refine Logs.mono (Logs.bind hots (Logs.pure none)) ?_
    intro c hc
    cases hc with
    | digit => exact Or.inl (Or.inl rfl)
    | chain accepts => exact absurd accepts hq
    | otsKey accepts => exact absurd accepts hq
    | tree accepts => exact absurd accepts hq

end Layer

/-! ## Verification -/

section Verify

variable (H : Hashes Id)

/-- The logging digest returns the digest and logs the calls of I and D. -/
theorem logs_messageDigest (R : Node) (pk : PublicKey) (M : Bytes) :
    Logs (messageDigest H.logging R pk M) (messageDigest H R pk M).run fun c =>
      c = .I R pk M ∨ c = .D R pk.S (H.I R pk M).run := by
  unfold messageDigest
  exact Logs.bind_run (logs_I H R pk M) rfl (logs_D H R pk.S _)

section VerifyCalls

variable (S : Node) (J : UInt32) (indices : Vector ℕ 18) (σ : Signature)

/-- Layer `ℓ` of the signature accepts: the digit hash that verification computes for the layer
qualifies. -/
def Accepts (ℓ : Fin 3) : Prop :=
  qualifies (Forged.digitHash H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ)
    (sigLayer σ ℓ)) = true

/-- The calls of F, G, H and T that `verifySignature` makes for the position `J` and the FORS
`indices`: the calls of the FORS part, and the calls of each layer that verification reaches. -/
inductive VerifyCall : Call → Prop
  | fors {c : Call} (call : ForsCall H S (pathPos J 0) indices σ.fors c) : VerifyCall c
  | layer {c : Call} (ℓ : Fin 3) (reached : ∀ ℓ' : Fin 3, ℓ' < ℓ → Accepts H S J indices σ ℓ')
    (call : LayerCall H S (pathPos J ℓ) (Forged.signed H S J indices σ ℓ) (sigLayer σ ℓ) c) :
    VerifyCall c

end VerifyCalls

/-- The logging `verifySignature` returns the value of `verifySignature` and logs the two calls
of the digest and the calls of `VerifyCall`. -/
theorem logs_verifySignature (pk : PublicKey) (M : Bytes) (σ : Signature) :
    Logs (verifySignature H.logging pk M σ) (verifySignature H pk M σ).run fun c =>
      c = .I σ.R pk M ∨ c = .D σ.R pk.S (H.I σ.R pk M).run ∨
      VerifyCall H pk.S (positionJ (messageDigest H σ.R pk M).run)
        (forsIndices (messageDigest H σ.R pk M).run) σ c := by
  unfold verifySignature
  refine Logs.mono
    (Logs.bind_run (logs_messageDigest H σ.R pk M) rfl
      (Logs.bind_run
        (logs_forsPublicKeyFromSig H pk.S (pathPos (positionJ (messageDigest H σ.R pk M).run) 0)
          (forsIndices (messageDigest H σ.R pk M).run) σ.fors)
        (Forged.forsPublicKeyFromSig_run ..)
        (Logs.bind_option_run
          (logs_xmssRootFromSig H pk.S (pathPos (positionJ (messageDigest H σ.R pk M).run) 0) _
            σ.layer0)
          (Forged.xmssRootFromSig_run ..) (Logs.pure false)
          fun V₁ => Logs.bind_option_run
            (logs_xmssRootFromSig H pk.S (pathPos (positionJ (messageDigest H σ.R pk M).run) 1)
              V₁ σ.layer1)
            (Forged.xmssRootFromSig_run ..) (Logs.pure false)
            fun V₂ => Logs.bind_option_run
              (logs_xmssRootFromSig H pk.S
                (pathPos (positionJ (messageDigest H σ.R pk M).run) 2) V₂ σ.layer2)
              (Forged.xmssRootFromSig_run ..) (Logs.pure false)
              fun V₃ => Logs.pure (V₃ == pk.root)))) ?_
  rintro c (rfl | rfl | hc)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · right
    cases hc with
    | fors call => exact Or.inl call
    | layer ℓ reached call =>
      right
      match ℓ, reached, call with
      | 0, _, call => exact Or.inl call
      | 1, reached, call =>
        exact Or.inr ⟨_, ite_eq_left (reached 0 (by decide)), Or.inl call⟩
      | 2, reached, call =>
        exact Or.inr ⟨_, ite_eq_left (reached 0 (by decide)),
          Or.inr ⟨_, ite_eq_left (reached 1 (by decide)), Or.inl call⟩⟩

/-- The logging `verifySignature` returns the value of `verifySignature`, from every log. -/
theorem verifySignature_logging_fst (pk : PublicKey) (M : Bytes) (σ : Signature)
    (log : Array Query) :
    ((verifySignature H.logging pk M σ).run log).run.1 = (verifySignature H pk M σ).run :=
  (logs_verifySignature H pk M σ).run_fst log

/-- A layer that recovers a root accepts, and the root is the root of `Bonsai.Forged`. -/
theorem accepts_of_recover (S : Node) (p : Position) (V V₁ : Node)
    (sig : XmssSig (height p.layer)) (h : (xmssRootFromSig H S p V sig).run = some V₁) :
    qualifies (Forged.digitHash H S p V sig) = true ∧ V₁ = Forged.root H S p V sig := by
  rw [Forged.xmssRootFromSig_run] at h
  split at h
  · rename_i hq
    exact ⟨hq, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

/-- Every layer of a verifying signature accepts. -/
theorem accepts_of_verify (pk : PublicKey) (M : Bytes) (σ : Signature)
    (hverify : (verifySignature H pk M σ).run = true) (ℓ : Fin 3) :
    Accepts H pk.S (positionJ (messageDigest H σ.R pk M).run)
      (forsIndices (messageDigest H σ.R pk M).run) σ ℓ := by
  simp only [verifySignature, Id.run_bind] at hverify
  generalize (messageDigest H σ.R pk M).run = D at hverify ⊢
  rw [Forged.forsPublicKeyFromSig_run] at hverify
  split at hverify
  · rename_i V₁ h₁
    obtain ⟨q₀, rfl⟩ := accepts_of_recover H _ _ _ _ _ h₁
    simp only [Id.run_bind] at hverify
    split at hverify
    · rename_i V₂ h₂
      obtain ⟨q₁, rfl⟩ := accepts_of_recover H _ _ _ _ _ h₂
      simp only [Id.run_bind] at hverify
      split at hverify
      · rename_i V₃ h₃
        obtain ⟨q₂, -⟩ := accepts_of_recover H _ _ _ _ _ h₃
        match ℓ with
        | 0 => exact q₀
        | 1 => exact q₁
        | 2 => exact q₂
      · exact absurd hverify (by simp)
    · exact absurd hverify (by simp)
  · exact absurd hverify (by simp)

end Verify

end ForgedTrace

/-! ## Forged calls are evaluated -/

open ForgedTrace

/-- **Forged calls are evaluated.** Every forged call that the collision events name for a
verifying signature is among the evaluations of verification with the logging hashes. -/
theorem forged_evaluated (H : Hashes Id) (pk : PublicKey) (M : Bytes) (σ : Signature)
    (hverify : (verifySignature H pk M σ).run = true) {c : Call}
    (hc : ForgedCall H pk.S (positionJ (messageDigest H σ.R pk M).run)
      (forsIndices (messageDigest H σ.R pk M).run) σ c) :
    Evaluated (trace (verifySignature H.logging pk M σ)) c := by
  have hacc := accepts_of_verify H pk M σ hverify
  refine (logs_verifySignature H pk M σ).evaluated (Or.inr (Or.inr ?_))
  cases hc with
  | tree ℓ j => exact .layer ℓ (fun ℓ' _ => hacc ℓ') (.tree (hacc ℓ) j)
  | otsKey ℓ => exact .layer ℓ (fun ℓ' _ => hacc ℓ') (.otsKey (hacc ℓ))
  | chain ℓ i s ge lt => exact .layer ℓ (fun ℓ' _ => hacc ℓ') (.chain (hacc ℓ) i s ge lt)
  | forsTree t j => exact .fors (.tree t j)
  | forsLeaf t => exact .fors (.leaf t)
  | forsRoots => exact .fors .roots

/-- The forged digit-hash call of each layer of a verifying signature is among the evaluations
of verification with the logging hashes. -/
theorem forged_digit_evaluated (H : Hashes Id) (pk : PublicKey) (M : Bytes) (σ : Signature)
    (hverify : (verifySignature H pk M σ).run = true) (ℓ : Fin 3) :
    let D := (messageDigest H σ.R pk M).run
    Evaluated (trace (verifySignature H.logging pk M σ))
      (.G pk.S (pathPos (positionJ D) ℓ).digitHash
        (Forged.signed H pk.S (positionJ D) (forsIndices D) σ ℓ) (sigLayer σ ℓ).counter) := by
  intro D
  have hacc := accepts_of_verify H pk M σ hverify
  exact (logs_verifySignature H pk M σ).evaluated
    (Or.inr (Or.inr (.layer ℓ (fun ℓ' _ => hacc ℓ') .digit)))

/-- Byte level: on a public key and a signature that decode, the evaluations of `verify` are
the evaluations of `verifySignature` on the decoded fields. -/
theorem trace_verify (H : Hashes Id) (pkb M sigb : Bytes) (pk : PublicKey) (σ : Signature)
    (hpk : PublicKey.decode pkb = some pk) (hσ : Signature.decode sigb = some σ) :
    trace (verify H.logging pkb M sigb) = trace (verifySignature H.logging pk M σ) := by
  unfold verify
  rw [hpk, hσ]

end Bonsai
