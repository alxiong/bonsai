import ROM.Target
import ROM.Exhaustion

/-!
# The digit-hash target (event 5a)

The class "a digit-hash match" of hop G3.4 → G4, bounded in the random-oracle model: a second
preimage of the accepted honest digit hash.

Plan: `fv/plans/proof-direct.md` (the game sequence; direct finish; organization in Lean: the
designated-target lemma); `fv/plans/lemmas.md` (ENC2, OTS1, OTS2, R5).

The declarations of this file other than the headline are in the namespace `ROM.Digit`.

**Headline** (`prEvent_residualWin_digitCollision_le`). For an adversary of cost at most `q`, in
the run of the direct finish (`ROM.directRun`), the probability that the adversary wins by the
residual event `Bonsai.ResidualKind.digitCollision` is at most `q / 2^160`. It holds in both key
modes and has no further hypothesis. It is the field `residual` of `ROM.Pending` at the kind
`digitCollision`.

The honest signer evaluates many counters under one digit-hash address, so the honest points are
not unique per address and the collision lemma `ROM.prEvent_honestCollision_le` does not apply.
The proof uses the designated-target lemma of `ROM/Target.lean` instead.

1. **Split.** The run is the experiment up to the end of the phase before the adversary
   (`instrumentedPrefix`), followed by the rest (`instrumentedSuffix`). The phase evaluates the
   honest structure of every position, so the cache at its end settles the counter search of
   every one-time key (`directPrefix_facts`, `searchSettled_of_structureAt`).
2. **Targets.** `digitTweak` is the tweak of a digit-hash point: its public seed and address.
   `digitTarget` designates, from the cache at the end of the phase, at most one target per
   tweak: the digit hash of the accepted counter of the one-time key with that digit-hash address
   (`digitHash_injective`). Rejected counters are not targets.
3. **The forged call is a fresh non-honest sample** (`targetHit_of_residualWin`). The forged
   digit-hash call of a winning run is cached, because verification evaluates it
   (`Bonsai.forged_digit_evaluated`, `ROM.cached_of_verify_evaluated`), and it has the answer of
   the accepted call. It was not sampled by an honest owner: every honestly sampled point is an
   evaluation of key generation, of the honest structure or of `sign`
   (`ROM.honest_point_mem_trace`), and every digit-hash evaluation of these is an evaluation of
   an honest counter search (`DigitOk`); among those of one address only the accepted counter
   qualifies, and the forged call differs from it. So it was sampled after the phase by the
   adversary or the final verification.
4. **Bound.** `ROM.prEvent_bind_targetHit_le` with the 20-byte answers of BLAKE2s points,
   `ε = 2^-160`.

**The digit-hash evaluations of the honest computations** (`digitOk_structureOn`,
`digitOk_sign`, `not_digit_keyGen`). The classification of `Bonsai/Classify.lean` says nothing
about digit-hash calls, so this file adds it. A computation that does not use the digit hash is
the same under two hash families that agree on the other roles (`AgreeOffG`, the lemmas
`*_congr`, each by unfolding). With the logging family and the family that logs everything but
digit-hash points (`quietImpl`), this shows that its logged run has no digit-hash entry
(`logs_of_congr`). The digit-hash evaluations of a counter search are followed directly
(`logs_searchFrom_digit`): the search for the node that the one-time key signs evaluates a counter
only after all smaller counters failed.

A forged call equal to an honest rejected call is no collision with the accepted call: its answer
does not qualify. This is the case `o.honest = true` of step 3.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

namespace Digit

/-! ## Computations that do not use the digit hash -/

section Congr

variable {m : Type → Type} [Monad m]

/-- Two hash families that agree on every role except the digit hash. -/
structure AgreeOffG (H₁ H₂ : Hashes m) : Prop where
  F : ∀ S A X, H₁.F S A X = H₂.F S A X
  H : ∀ S A L R, H₁.H S A L R = H₂.H S A L R
  T : ∀ S A X, H₁.T S A X = H₂.T S A X
  I : ∀ R pk M, H₁.I R pk M = H₂.I R pk M
  D : ∀ R S d, H₁.D R S d = H₂.D R S d
  paramHash : H₁.paramHash = H₂.paramHash
  seed : ∀ K mode role hashP, H₁.seed K mode role hashP = H₂.seed K mode role hashP
  randomizer : ∀ prf S M c, H₁.randomizer prf S M c = H₂.randomizer prf S M c
  sibling : ∀ prf S A, H₁.sibling prf S A = H₂.sibling prf S A

variable {H₁ H₂ : Hashes m} (h : AgreeOffG H₁ H₂)
include h

/-- `forsParent` does not use the digit hash. -/
theorem forsParent_congr (S : Node) (p : Position) :
    forsParent H₁ S p = forsParent H₂ S p := by
  funext i j L R
  simp only [forsParent, h.H]

/-- `treeParent` does not use the digit hash. -/
theorem treeParent_congr (S : Node) (p : Position) :
    treeParent H₁ S p = treeParent H₂ S p := by
  funext i j L R
  simp only [treeParent, h.H]

/-- `derivedSibling` does not use the digit hash. -/
theorem derivedSibling_congr (S prf : Node) (p : Position) :
    derivedSibling H₁ S prf p = derivedSibling H₂ S prf p := by
  funext i
  simp only [derivedSibling, h.sibling]

/-- `forsSign` does not use the digit hash. -/
theorem forsSign_congr (k : Seeds) (p : Position) (indices : Vector ℕ 18) :
    forsSign H₁ k p indices = forsSign H₂ k p indices := by
  simp only [forsSign, forsTree, forsSecret, forsLeaf, forsParent_congr h, forsPublicKey, h.F,
    h.T]

/-- `xmssTree` does not use the digit hash. -/
theorem xmssTree_congr (k : Seeds) (p : Position) :
    xmssTree H₁ k p = xmssTree H₂ k p := by
  simp only [xmssTree, otsLeaf, otsChainValue, otsSecret, chain, otsPublicKey,
    treeParent_congr h, derivedSibling_congr h, h.F, h.T]

/-- `signedNode` does not use the digit hash. -/
theorem signedNode_congr (k : Seeds) (p : Position) :
    signedNode H₁ k p = signedNode H₂ k p := by
  simp only [signedNode, xmssRoot, forsSign_congr h, xmssTree_congr h]

/-- `keyGen` does not use the digit hash. -/
theorem keyGen_congr (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    keyGen H₁ K S mode = keyGen H₂ K S mode := by
  simp only [keyGen, deriveSeeds, xmssRoot, xmssTree_congr h, h.paramHash, h.seed]

/-- `randomizerCandidate` does not use the digit hash. -/
theorem randomizerCandidate_congr (sk : SecretKey) (M : Bytes) :
    randomizerCandidate H₁ sk M = randomizerCandidate H₂ sk M := by
  funext c
  simp only [randomizerCandidate, messageDigest, h.randomizer, h.I, h.D]

/-- `findRandomizer` does not use the digit hash. -/
theorem findRandomizer_congr (sk : SecretKey) (M : Bytes) :
    findRandomizer H₁ sk M = findRandomizer H₂ sk M := by
  simp only [findRandomizer, randomizerCandidate_congr h]

/-- `otsChainValue` does not use the digit hash. -/
theorem otsChainValue_congr (k : Seeds) (p : Position) (i s : ℕ) :
    otsChainValue H₁ k p i s = otsChainValue H₂ k p i s := by
  simp only [otsChainValue, otsSecret, chain, h.F]

end Congr

/-! ## Logging everything but digit-hash points -/

section Quiet

/-- Whether a point is the point of a digit-hash call: a BLAKE2s point with an input of 86
bytes. -/
def isDigitPoint : Point → Bool
  | .blake2s input => input.size == 86
  | _ => false

/-- The point of a digit-hash call is a digit-hash point. -/
theorem isDigitPoint_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    isDigitPoint (Call.G S A V c).point = true := by
  simp [isDigitPoint, Call.point]

/-- The point of an F call is not a digit-hash point: its input has 106 bytes. -/
theorem isDigitPoint_F (S : Node) (A : Address) (X : Node) :
    isDigitPoint (Call.F S A X).point = false := by
  simp [isDigitPoint, Call.point]

/-- The point of an H call is not a digit-hash point: its input has 126 bytes. -/
theorem isDigitPoint_H (S : Node) (A : Address) (L R : Node) :
    isDigitPoint (Call.H S A L R).point = false := by
  simp [isDigitPoint, Call.point]

variable (f : QueryImpl hashSpec Id)

/-- The table `f` as a handler that appends every evaluation to a log, except the evaluations at
digit-hash points. -/
def quietImpl : QueryImpl hashSpec (StateT (Array Query) Id) :=
  ⟨fun point => if isDigitPoint point = true then (do
      let out ← (f point : Id point.Out)
      return out) else logImpl f point⟩

/-- A handler that answers from the table `f` and appends to the log only entries that satisfy
`P` gives the value of the table and a log whose new entries satisfy `P`. -/
theorem run_simulateQ_of_step {α : Type} (impl : QueryImpl hashSpec (StateT (Array Query) Id))
    (P : Query → Prop)
    (himpl : ∀ t log, ((impl t).run log).run.1 = (f t).run ∧
      ∀ q ∈ ((impl t).run log).run.2, q ∈ log ∨ P q)
    (oa : OracleComp hashSpec α) (log : Array Query) :
    ((simulateQ impl oa).run log).run.1 = (simulateQ f oa).run ∧
      ∀ q ∈ ((simulateQ impl oa).run log).run.2, q ∈ log ∨ P q := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure x => exact ⟨rfl, fun q hq => .inl hq⟩
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    obtain ⟨h1, h2⟩ := himpl t log
    obtain ⟨ih1, ih2⟩ := ih ((impl t).run log).run.1 ((impl t).run log).run.2
    have e : (simulateQ f (k ((impl t).run log).run.1)).run = (simulateQ f (k (f t).run)).run := by
      rw [h1]
    refine ⟨ih1.trans e, fun q hq => ?_⟩
    rcases ih2 q hq with h | h
    · exact h2 q h
    · exact .inr h

/-- The value of a computation with the logging hash functions of a table is its value under the
table, from every log. -/
theorem logging_run_fst {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g) (log : Array Query) :
    ((g (StateT (Array Query) Id) (Hashes.ofTable f).logging).run log).run.1 =
      (g Id (Hashes.ofTable f)).run := by
  rw [← ofImpl_logImpl, ← hg.simulateQ_oracle_hash, ← hg.simulateQ_oracle_hash]
  exact (run_simulateQ_of_step f (logImpl f) (fun _ => True)
    (fun t log => ⟨rfl, fun _ _ => .inr trivial⟩) _ log).1

/-- A logged run returns the value of the plain run. -/
theorem logs_value {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g) {P : Query → Prop} {Q : α → Prop}
    (h : Classify.Logs P (g (StateT (Array Query) Id) (Hashes.ofTable f).logging) Q) :
    Classify.Logs P (g (StateT (Array Query) Id) (Hashes.ofTable f).logging)
      (fun a => a = (g Id (Hashes.ofTable f)).run) :=
  fun log hlog => ⟨logging_run_fst f hg log, (h log hlog).2⟩

/-- At a point that is not a digit-hash point, the quiet handler is the logging handler. -/
theorem query_quietImpl {point : Point} (h : isDigitPoint point = false) :
    (Hashes.ofImpl (logImpl f)).query point = (Hashes.ofImpl (quietImpl f)).query point := by
  cases point <;> simp [Hashes.query, Hashes.ofImpl, quietImpl, h]

/-- The logging hash functions and the quiet ones agree on every role except the digit hash. -/
theorem agreeOffG_quiet : AgreeOffG (Hashes.ofImpl (logImpl f)) (Hashes.ofImpl (quietImpl f)) where
  F S A X := query_quietImpl f (isDigitPoint_F S A X)
  H S A L R := query_quietImpl f (isDigitPoint_H S A L R)
  T _ _ _ := congrArg (first20 <$> ·) (query_quietImpl f rfl)
  I _ _ _ := query_quietImpl f rfl
  D _ _ _ := query_quietImpl f rfl
  paramHash := query_quietImpl f rfl
  seed _ _ _ _ := congrArg (first20 <$> ·) (query_quietImpl f rfl)
  randomizer _ _ _ _ := congrArg (first20 <$> ·) (query_quietImpl f rfl)
  sibling _ _ _ := congrArg (first20 <$> ·) (query_quietImpl f rfl)

/-- **A computation that does not use the digit hash logs no digit-hash point.** Let `g` be a
natural computation that is the same under hash families that agree off the digit hash. Its
logged run returns the value of the plain run, and every entry it logs satisfies any predicate
that holds at the points that are not digit-hash points. -/
theorem logs_of_congr {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g)
    (hcongr : g (StateT (Array Query) Id) (Hashes.ofImpl (logImpl f)) =
      g (StateT (Array Query) Id) (Hashes.ofImpl (quietImpl f)))
    {P : Query → Prop} (hP : ∀ q, isDigitPoint q.point = false → P q) :
    Classify.Logs P (g (StateT (Array Query) Id) (Hashes.ofTable f).logging)
      (fun a => a = (g Id (Hashes.ofTable f)).run) := by
  have himpl : ∀ t log, ((quietImpl f t).run log).run.1 = (f t).run ∧
      ∀ q ∈ ((quietImpl f t).run log).run.2, q ∈ log ∨ isDigitPoint q.point = false := by
    intro t log
    by_cases ht : isDigitPoint t = true
    · simp only [quietImpl, ht, ite_true]
      exact ⟨rfl, fun q hq => .inl hq⟩
    · simp only [quietImpl, ht]
      refine ⟨rfl, fun q hq => ?_⟩
      rcases Array.mem_push.mp hq with hq | rfl
      · exact .inl hq
      · exact .inr (by simpa using ht)
  intro log hlog
  rw [← ofImpl_logImpl, hcongr, ← hg.simulateQ_oracle_hash, ← hg.simulateQ_oracle_hash]
  obtain ⟨h1, h2⟩ := run_simulateQ_of_step f (quietImpl f)
    (fun q => isDigitPoint q.point = false) himpl _ log
  exact ⟨h1, fun q hq => (h2 q hq).elim (hlog q) (hP q)⟩

end Quiet

/-! ## The digit-hash evaluations of the honest computations -/

section DigitCalls

open Classify

variable (f : QueryImpl hashSpec Id)

/-- **A classified digit-hash evaluation.** If the evaluation `q` is at a digit-hash point, it is
the digit hash of the node that the one-time key at some position `p` signs, at some counter; and
if that digit hash qualifies, the counter is the one that the honest search at `p` returns. -/
def DigitOk (H : Hashes Id) (k : Seeds) (q : Query) : Prop :=
  isDigitPoint q.point = true → ∃ (p : Position) (cnt : UInt32),
    q.point = (Call.G k.S p.digitHash (Honest.signedNode H k p) cnt).point ∧
      (qualifies (digitHash H k.S p (Honest.signedNode H k p) cnt).run = true →
        ∃ d, Honest.counter H k p = some (cnt, d))

/-- An evaluation at a point that is not a digit-hash point is classified. -/
theorem digitOk_of_not_digit {H : Hashes Id} {k : Seeds} (q : Query)
    (h : isDigitPoint q.point = false) : DigitOk H k q := fun h' => by
  rw [h] at h'
  cases h'

variable {f} (k : Seeds)

/-- The logged counter search of a one-time key for the node it signs: every evaluation is the
digit hash of that node at a counter below which no counter qualifies. -/
theorem logs_searchFrom_digit (H : Hashes Id) (p : Position) (fuel : ℕ) (c₀ : UInt32)
    (hfuel : c₀.toNat + fuel ≤ 2 ^ 32)
    (hlt : ∀ c' < c₀,
      qualifies (digitHash H k.S p (Honest.signedNode H k p) c').run = false) :
    Logs (DigitOk H k)
      (searchFrom (otsAttempt H.logging k.S p (Honest.signedNode H k p)) fuel c₀)
      (fun _ => True) := by
  induction fuel generalizing c₀ with
  | zero => exact Logs.pure trivial
  | succ fuel ih =>
    unfold searchFrom
    refine Logs.bind (Q := fun r => r = (otsAttempt H k.S p (Honest.signedNode H k p) c₀).run)
      ?_ ?_
    · unfold otsAttempt
      refine Logs.bind (logs_query H (Call.G k.S p.digitHash (Honest.signedNode H k p) c₀).point
        fun _ => ⟨p, c₀, rfl, fun hq => ?_⟩) ?_
      · exact ⟨_, (Bonsai.Ots.otsCounter_eq_some H k.S p _ c₀ _).mpr ⟨hq, rfl, hlt⟩⟩
      · rintro _ rfl
        exact Logs.pure rfl
    · rintro (_ | result) hr
      · refine ih (c₀ + 1) ?_ fun c' hc' => ?_
        · have : (c₀ + 1).toNat ≤ c₀.toNat + 1 := by
            rw [UInt32.toNat_add]
            exact Nat.mod_le _ _
          omega
        · have h1 : c'.toNat < (c₀ + 1).toNat := UInt32.lt_iff_toNat_lt.mp hc'
          have h2 : (c₀ + 1).toNat ≤ c₀.toNat + 1 := by
            rw [UInt32.toNat_add]
            exact Nat.mod_le _ _
          rcases Nat.lt_or_ge c'.toNat c₀.toNat with h | h
          · exact hlt c' (UInt32.lt_iff_toNat_lt.mpr h)
          · obtain rfl : c' = c₀ := UInt32.toNat_inj.mp (by omega)
            have hrun := hr.symm
            rw [Bonsai.SpecLemmas.otsAttempt_run] at hrun
            by_contra hq
            rw [ite_eq_left (by simpa using hq)] at hrun
            cases hrun
      · exact Logs.pure trivial

/-- The logged counter search of a one-time key for the node it signs. -/
theorem logs_otsCounter_digit (H : Hashes Id) (p : Position) :
    Logs (DigitOk H k) (otsCounter H.logging k.S p (Honest.signedNode H k p)) (fun _ => True) :=
  logs_searchFrom_digit k H p _ 0 (by simp) fun c' hc' => absurd hc' (by simp)

variable (f)

/-- `xmssTree` is natural in the monad. -/
theorem xmssTree_natural (p : Position) : Natural fun _ _ H => xmssTree H k p :=
  ⟨fun F H => map_xmssTree F H k p⟩

/-- `otsChainValue` is natural in the monad. -/
theorem otsChainValue_natural (p : Position) (i s : ℕ) :
    Natural fun _ _ H => otsChainValue H k p i s :=
  ⟨fun F H => map_otsChainValue F H k p i s⟩

/-- The logged run of `forsSign` has no digit-hash evaluation. -/
theorem logs_forsSign_digit (p : Position) (indices : Vector ℕ 18) {P : Query → Prop}
    (hP : ∀ q, isDigitPoint q.point = false → P q) :
    Logs P (forsSign (Hashes.ofTable f).logging k p indices)
      (fun a => a = (forsSign (Hashes.ofTable f) k p indices).run) :=
  logs_of_congr f (forsSign_natural k p indices) (forsSign_congr (agreeOffG_quiet f) k p indices)
    hP

/-- The logged run of `xmssTree` has no digit-hash evaluation. -/
theorem logs_xmssTree_digit (p : Position) {P : Query → Prop}
    (hP : ∀ q, isDigitPoint q.point = false → P q) :
    Logs P (xmssTree (Hashes.ofTable f).logging k p)
      (fun a => a = (xmssTree (Hashes.ofTable f) k p).run) :=
  logs_of_congr f (xmssTree_natural k p) (xmssTree_congr (agreeOffG_quiet f) k p) hP

/-- The logged run of `signedNode` has no digit-hash evaluation, and returns the honest signed
node. -/
theorem logs_signedNode_digit (p : Position) {P : Query → Prop}
    (hP : ∀ q, isDigitPoint q.point = false → P q) :
    Logs P (signedNode (Hashes.ofTable f).logging k p)
      (fun a => a = Honest.signedNode (Hashes.ofTable f) k p) :=
  logs_of_congr f (signedNode_natural k p) (signedNode_congr (agreeOffG_quiet f) k p) hP

/-- **The digit-hash evaluations of the honest structure on a path are search evaluations.** -/
theorem logs_structureAt_digit (J : UInt32) :
    Logs (DigitOk (Hashes.ofTable f) k) (structureAt (Hashes.ofTable f).logging k J)
      (fun _ => True) := by
  have hP := fun q => digitOk_of_not_digit (H := Hashes.ofTable f) (k := k) q
  unfold structureAt
  refine Logs.bind (logs_forsSign_digit f k _ _ hP) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree_digit f k _ hP) fun _ _ => ?_
  refine Logs.bind (logs_signedNode_digit f k _ hP) ?_
  rintro _ rfl
  refine Logs.bind (logs_otsCounter_digit k _ _) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree_digit f k _ hP) fun _ _ => ?_
  refine Logs.bind (logs_signedNode_digit f k _ hP) ?_
  rintro _ rfl
  refine Logs.bind (logs_otsCounter_digit k _ _) fun _ _ => ?_
  refine Logs.bind (logs_xmssTree_digit f k _ hP) fun _ _ => ?_
  refine Logs.bind (logs_signedNode_digit f k _ hP) ?_
  rintro _ rfl
  exact Logs.bind (logs_otsCounter_digit k _ _) fun _ _ => Logs.pure trivial

/-- The digit-hash evaluations of the honest structure on the paths of a list of positions are
search evaluations. -/
theorem logs_structureOn_digit (positions : List UInt32) :
    Logs (DigitOk (Hashes.ofTable f) k) (structureOn (Hashes.ofTable f).logging k positions)
      (fun _ => True) := by
  unfold structureOn
  induction positions with
  | nil => exact Logs.pure trivial
  | cons J rest ih =>
    show Logs _ (structureAt (Hashes.ofTable f).logging k J >>=
      fun _ => rest.forM (structureAt (Hashes.ofTable f).logging k)) _
    exact Logs.bind (logs_structureAt_digit f k J) fun _ _ => ih

/-- The logged run of `otsSign` for the node that the one-time key signs. -/
theorem logs_otsSign_digit (p : Position) :
    Logs (DigitOk (Hashes.ofTable f) k)
      (otsSign (Hashes.ofTable f).logging k p (Honest.signedNode (Hashes.ofTable f) k p))
      (fun _ => True) := by
  have hP := fun q => digitOk_of_not_digit (H := Hashes.ofTable f) (k := k) q
  unfold otsSign
  refine Logs.bind (logs_otsCounter_digit k _ p) ?_
  rintro (_ | ⟨counter, d⟩) -
  · exact Logs.pure trivial
  · refine Logs.bind (Q := fun _ => True) ?_ fun _ _ => Logs.pure trivial
    exact (Logs.ofFnM fun i : Fin 53 => logs_of_congr f (otsChainValue_natural k p i d[i])
      (otsChainValue_congr (agreeOffG_quiet f) k p i d[i]) hP).mono fun _ _ => trivial

/-- The logged run of `xmssSign` for the node that the one-time key signs. -/
theorem logs_xmssSign_digit (p : Position) :
    Logs (DigitOk (Hashes.ofTable f) k)
      (xmssSign (Hashes.ofTable f).logging k p (Honest.signedNode (Hashes.ofTable f) k p))
      (fun _ => True) := by
  have hP := fun q => digitOk_of_not_digit (H := Hashes.ofTable f) (k := k) q
  unfold xmssSign
  refine Logs.bind (logs_otsSign_digit f k p) ?_
  rintro (_ | ⟨counter, chains⟩) -
  · exact Logs.pure trivial
  · refine Logs.bind (logs_xmssTree_digit f k p hP) ?_
    rintro ⟨root, path⟩ -
    exact Logs.pure trivial

/-- **The digit-hash evaluations of signing are search evaluations.** -/
theorem logs_signDetail_digit (sk : SecretKey) (M : Bytes) :
    Logs (DigitOk (Hashes.ofTable f) sk.toSeeds) (signDetail (Hashes.ofTable f).logging sk M)
      (fun _ => True) := by
  have hP := fun q => digitOk_of_not_digit (H := Hashes.ofTable f) (k := sk.toSeeds) q
  unfold signDetail
  refine Logs.bind (logs_of_congr f (findRandomizer_natural sk M)
    (findRandomizer_congr (agreeOffG_quiet f) sk M) hP) ?_
  rintro (_ | ⟨rc, R, D⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_forsSign_digit f _ _ _ hP) ?_
  rintro ⟨V0, fors⟩ hfs
  obtain rfl : V0 = Honest.signedNode (Hashes.ofTable f) sk.toSeeds
      (pathPos (positionJ D) 0) := by
    change V0 = (signedNode (Hashes.ofTable f) sk.toSeeds
      (Bonsai.SpecLemmas.pathPosition (positionJ D) 0)).run
    rw [Bonsai.Ots.signedNode_pathPosition_zero,
      Bonsai.SpecLemmas.forsSign_fst_congr _ _ _ _ (forsIndices D)]
    exact congrArg Prod.fst hfs
  refine Logs.bind (logs_value f (xmssSign_natural _ _ _)
    (logs_xmssSign_digit f _ (pathPos (positionJ D) 0))) ?_
  rintro (_ | ⟨layer0, V1⟩) h0
  · exact Logs.pure trivial
  obtain rfl : V1 = Honest.signedNode (Hashes.ofTable f) sk.toSeeds
      (pathPos (positionJ D) 1) := by
    change V1 = (signedNode (Hashes.ofTable f) sk.toSeeds
      (Bonsai.SpecLemmas.pathPosition (positionJ D) 1)).run
    rw [Bonsai.Ots.signedNode_pathPosition_one]
    exact Bonsai.Ots.xmssSign_root _ _ _ _ _ _ h0.symm
  refine Logs.bind (logs_value f (xmssSign_natural _ _ _)
    (logs_xmssSign_digit f _ (pathPos (positionJ D) 1))) ?_
  rintro (_ | ⟨layer1, V2⟩) h1
  · exact Logs.pure trivial
  obtain rfl : V2 = Honest.signedNode (Hashes.ofTable f) sk.toSeeds
      (pathPos (positionJ D) 2) := by
    change V2 = (signedNode (Hashes.ofTable f) sk.toSeeds
      (Bonsai.SpecLemmas.pathPosition (positionJ D) 2)).run
    rw [Bonsai.Ots.signedNode_pathPosition_two]
    exact Bonsai.Ots.xmssSign_root _ _ _ _ _ _ h1.symm
  refine Logs.bind (logs_xmssSign_digit f _ (pathPos (positionJ D) 2)) ?_
  rintro (_ | ⟨layer2, V3⟩) -
  · exact Logs.pure trivial
  exact Logs.pure trivial

/-- Every digit-hash evaluation of `sign` is a search evaluation. -/
theorem digitOk_sign (sk : SecretKey) (M : Bytes) :
    ∀ q ∈ trace (sign (Hashes.ofTable f).logging sk M),
      DigitOk (Hashes.ofTable f) sk.toSeeds q := by
  refine Logs.trace (Q := fun _ => True) ?_
  unfold sign
  exact Logs.bind (logs_signDetail_digit f sk M) fun _ _ => Logs.pure trivial

/-- Every digit-hash evaluation of the honest structure is a search evaluation. -/
theorem digitOk_structureOn (positions : List UInt32) :
    ∀ q ∈ trace (structureOn (Hashes.ofTable f).logging k positions),
      DigitOk (Hashes.ofTable f) k q :=
  (logs_structureOn_digit f k positions).trace

/-- Key generation evaluates no digit hash. -/
theorem not_digit_keyGen (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    ∀ q ∈ trace (keyGen (Hashes.ofTable f).logging K S mode), isDigitPoint q.point = false :=
  (logs_of_congr f (natural_keyGen K S mode) (keyGen_congr (agreeOffG_quiet f) K S mode)
    (P := fun q => isDigitPoint q.point = false) fun _ h => h).trace

end DigitCalls
/-! ## Targets and the forged call -/

section Target

/-- The tweak of a digit-hash point: the public seed and the address of the call. Other points
have no tweak. -/
def digitTweak (point : Point) : Option (Node × Address) :=
  match Enc.decode Enc.zeroNode point with
  | some (.G S A _ _) => some (S, A)
  | _ => none

/-- The tweak of a digit-hash call is its public seed and its address. -/
theorem digitTweak_point (S : Node) (A : Address) (V : Node) (c : UInt32) :
    digitTweak (Call.G S A V c).point = some (S, A) := by
  rw [digitTweak, Enc.decode_G]

/-- The digit-hash address determines the position of the one-time key (ENC1). -/
theorem digitHash_injective {p p' : Position} (h : p.digitHash = p'.digitHash) : p = p' := by
  obtain ⟨hl, ht, -, ha, -, -⟩ := Classify.address_eq h
  exact Classify.position_eq hl ht ha

open Classical in
/-- **The designated target of a digit-hash address**, under the hash family `H` for the seeds
`k`: the digit hash of the accepted counter of the one-time key whose digit-hash address it is.
There is no target under another public seed, at an address that is not a digit-hash address, or
when the honest search is exhausted. -/
noncomputable def digitTarget (H : Hashes Id) (k : Seeds) (w : Node × Address) : Option Node :=
  if h : w.1 = k.S ∧ ∃ p : Position, p.digitHash = w.2 then
    (Honest.counter H k h.2.choose).map fun r =>
      (digitHash H k.S h.2.choose (Honest.signedNode H k h.2.choose) r.1).run
  else none

/-- The target at the digit-hash address of the one-time key at `p`: the digit hash of the counter
that the honest search at `p` returns. -/
theorem digitTarget_apply (H : Hashes Id) (k : Seeds) (p : Position) :
    digitTarget H k (k.S, p.digitHash) = (Honest.counter H k p).map fun r =>
      (digitHash H k.S p (Honest.signedNode H k p) r.1).run := by
  have h : (k.S, p.digitHash).1 = k.S ∧ ∃ p' : Position, p'.digitHash = (k.S, p.digitHash).2 :=
    ⟨rfl, p, rfl⟩
  rw [digitTarget, dite_eq_left_of_eq_true (eq_true h), digitHash_injective h.2.choose_spec]

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- The phase before the adversary of the direct finish. -/
abbrev directPre (sk : SecretKey) : OracleComp gameSpec Unit :=
  honestStructure sk (OracleComp gameSpec) Hashes.oracle

/-- At the end of the phase before the adversary of the direct finish: every logged point is
cached and has an honest owner, every cached point is logged, and the cache settles the honest
structure of the key. -/
theorem directPrefix_facts {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumentedPrefix mode directPre)).run OwnedCache.empty)) :
    y.2.Logged ∧ y.2.Covered ∧ (∀ e ∈ y.2.log, e.1.honest = true) ∧
      honestStructure y.1.2.2 Option (Hashes.ofCache y.2.cache) = some () := by
  refine ⟨logged_of_mem_support_run _ logged_empty hy,
    covered_of_mem_support_run _ covered_empty hy,
    honest_of_otherCount_eq_zero Owner.honest (Nat.le_zero.mp
      (otherCount_le_of_mem_support_run Owner.honest
        (isQueryBoundP_instrumentedPrefix mode directPre) OwnedCache.empty hy)), ?_⟩
  unfold instrumentedPrefix at hy
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff, ownedRomImpl_run_liftM, support_map,
    Set.mem_image] at hy
  obtain ⟨_, ⟨K, -, rfl⟩, _, ⟨S, -, rfl⟩, ⟨sk, s₁⟩, -, ⟨_, s₁'⟩, hp, rfl⟩ := hy
  exact (natural_honestStructure sk).ofCache_of_mem_support_run (tagged_run _ _ hp).1

/-- From the adversary on, the instrumented experiment makes at most `q` hash queries with
non-honest owners. -/
theorem isQueryBoundP_instrumentedSuffix (hA : A.QueryBound q qs)
    (post : Transcript → OracleComp gameSpec Unit) (x : Vector UInt8 40 × Node × SecretKey) :
    IsQueryBoundP (instrumentedSuffix A post x) (IsOtherQuery Owner.honest) q := by
  unfold instrumentedSuffix
  exact isQueryBoundP_adversary_verify (hA.hash _) x.2.2 _ fun z valid =>
    isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun _ =>
      isQueryBoundP_pure _ _ _

/-- The content of a collision of two digit-hash calls. -/
theorem collision_digit {H : Hashes Id} {c₁ c₂ : Call} (h : Collision H c₁ c₂) {S S' : Node}
    {A A' : Address} {V V' : Node} {c c' : UInt32} (h₁ : c₁ = .G S A V c)
    (h₂ : c₂ = .G S' A' V' c') : (V', c') ≠ (V, c) ∧ H.G S A V' c' = H.G S A V c := by
  cases h with
  | G S₀ A₀ V₀ c₀ V₀' c₀' ne eq =>
    injection h₁ with h1 h2 h3 h4
    injection h₂ with h5 h6 h7 h8
    subst h1 h2 h3 h4 h7 h8
    exact ⟨ne, eq⟩
  | F => cases h₁
  | H => cases h₁
  | T => cases h₁

/-- **The digit-hash collision of the extraction theorem is a hit of the designated target.**
Take a run of the direct finish, split at the end of the phase before the adversary into the
state `y.2` and the rest. If the adversary wins by a digit-hash collision, then a point sampled
after `y.2` by a query with a non-honest owner has, as its answer, the target of its tweak that
the cache of `y.2` designates. -/
theorem targetHit_of_residualWin
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumentedPrefix mode directPre)).run OwnedCache.empty))
    {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumentedSuffix A (fun _ => pure ()) y.1)).run y.2))
    (hres : ResidualWin .digitCollision z) :
    TargetHit Owner.honest digitTweak nodeTag
      (digitTarget (Hashes.ofTable (tableOf y.2.cache)) y.1.2.2.toSeeds) y.2 z.2 := by
  have hzd : z ∈ support (directRun mode A) := by
    unfold directRun
    rw [instrumented_eq_prefix_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
    exact ⟨y, hy, hz⟩
  obtain ⟨-, hcov, hhon, hstruct⟩ := directPrefix_facts hy
  have hsk : z.1.sk = y.1.2.2 := by
    have h := mem_support_of_mem_support_simulateQ_run _ _ _ hz
    simp only [instrumentedSuffix, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    rw [h]
  rw [← hsk] at hstruct ⊢
  have hle : y.2.cache ≤ z.2.cache := (le_of_mem_support_run _ hz).2
  have hf := tableOf_agrees z.2.cache
  have hf₁ := tableOf_agrees y.2.cache
  have hf' : y.2.cache.AgreesWithFn (tableOf z.2.cache) := agreesWithFn_of_le hle hf
  obtain ⟨hwin, σ, hσ, hev⟩ := hres
  -- the verification of the forgery under the table of the final cache
  have hver : (verifySignature (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.publicKey z.1.M
      σ).run = true := by
    have hk := keyGen_tableOf hzd
    obtain ⟨hver, -⟩ := forgery_of_wins_instrumented hzd hwin hf
    obtain ⟨pk, σ', hpk, hσ', hvs⟩ := verify_run_true _ _ _ _ hver
    obtain rfl : (keyGen (Hashes.ofTable (tableOf z.2.cache)) z.1.K z.1.S mode).run.publicKey =
        pk := Option.some.inj ((Bonsai.SpecLemmas.PublicKey.decode_encode _).symm.trans hpk)
    obtain rfl : σ = σ' := Option.some.inj (hσ.symm.trans hσ')
    rw [hk] at hvs
    exact hvs
  -- the forged digit-hash calls are cached
  have hforged : ∀ ℓ : Fin 3, (z.2.cache (Call.G z.1.sk.S
      (pathPos (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R
        z.1.sk.publicKey z.1.M).run) ℓ).digitHash
      (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S
        (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
          z.1.M).run)
        (forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
          z.1.M).run) σ ℓ) (sigLayer σ ℓ).counter).point).isSome = true := fun ℓ =>
    cached_of_verify_evaluated hzd hf hσ
      (forged_digit_evaluated (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.publicKey z.1.M σ
        hver ℓ)
  generalize positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
    z.1.M).run = J at hev hforged
  generalize forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R
    z.1.sk.publicKey z.1.M).run = indices at hev hforged
  generalize hH : Hashes.ofTable (tableOf z.2.cache) = H at hev hforged
  cases hev with
  | digitCollision ℓ live c d counter collision =>
    subst hH
    -- the phase before the adversary settles the search at the position of the event
    obtain ⟨V, r, hV, hr⟩ :=
      searchSettled_of_structureAt (forM_option_mem hstruct (mem_allPositions J)) ℓ
    have hVf : Honest.signedNode (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = V :=
      (signedNode_natural _ _).ofTable_of_ofCache hV hf'
    have hVf₁ : Honest.signedNode (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = V := (signedNode_natural _ _).ofTable_of_ofCache hV hf₁
    have hrf : Honest.counter (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = r := by
      rw [Honest.counter, hVf]
      exact (otsCounter_natural _ _ _).ofTable_of_ofCache hr hf'
    have hrf₁ : Honest.counter (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = r := by
      rw [Honest.counter, hVf₁]
      exact (otsCounter_natural _ _ _).ofTable_of_ofCache hr hf₁
    obtain rfl : r = some (c, d) := hrf.symm.trans counter
    -- the accepted digit hash is cached at the end of the phase
    have hatt : otsAttempt (Hashes.ofCache y.2.cache) z.1.sk.S (pathPos J ℓ) V c =
        some (some d) := searchFrom_option_eq_some_some _ _ _ _ hr
    obtain ⟨g, hg⟩ : ∃ g,
        y.2.cache (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point = some g := by
      unfold otsAttempt at hatt
      obtain ⟨g, hg, -⟩ := Option.bind_eq_some_iff.mp hatt
      exact ⟨g, hg⟩
    have hga : tableOf z.2.cache (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point = g :=
      hf' hg
    have hga₁ : tableOf y.2.cache (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point = g :=
      hf₁ hg
    have htgt : digitTarget (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (z.1.sk.S, (pathPos J ℓ).digitHash) = some g := by
      rw [digitTarget_apply, hrf₁, Option.map_some, hVf₁]
      exact congrArg some hga₁
    have hga' : tableOf z.2.cache (Call.G z.1.sk.S (pathPos J ℓ).digitHash
        (Honest.signedNode (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds (pathPos J ℓ))
        c).point = g := hVf.symm ▸ hga
    have hqual : qualifies g = true :=
      hga' ▸ ((Bonsai.Ots.otsCounter_eq_some _ _ _ _ _ _).mp counter).1
    obtain ⟨ne, eq⟩ := collision_digit collision rfl rfl
    · -- the forged digit hash is cached, with the accepted answer
      have hcached := hforged ℓ
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hcached
      have heq : tableOf z.2.cache (Call.G z.1.sk.S (pathPos J ℓ).digitHash
          (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S J indices σ ℓ)
          (sigLayer σ ℓ).counter).point = g := Eq.trans eq hga'
      obtain rfl : u = g := (hf hu).symm.trans heq
      obtain ⟨o, ho⟩ := covered_of_mem_support_run _ hcov hz _ hcached
      cases hoh : o.honest with
      | false =>
        refine ⟨(o, _), ho, hoh, ?_, u, hu, (z.1.sk.S, (pathPos J ℓ).digitHash),
          digitTweak_point _ _ _ _, htgt⟩
        exact (mem_log_of_mem_support_run _ hz _ ho).resolve_left fun hmem => by
          have := hhon _ hmem
          rw [hoh] at this
          cases this
      | true =>
        exfalso
        -- an honestly sampled digit-hash point is a search evaluation
        have hfin : ∀ q : Query,
            DigitOk (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds q →
            q.point = (Call.G z.1.sk.S (pathPos J ℓ).digitHash
              (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S J indices σ ℓ)
              (sigLayer σ ℓ).counter).point → False := by
          intro q hok hp
          obtain ⟨p', cnt, hpt, hq'⟩ := hok (by rw [hp]; exact isDigitPoint_G _ _ _ _)
          rw [hp] at hpt
          have hcall : Call.G z.1.sk.S (pathPos J ℓ).digitHash
              (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S J indices σ ℓ)
              (sigLayer σ ℓ).counter =
              Call.G z.1.sk.S p'.digitHash
                (Honest.signedNode (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds p') cnt :=
            Enc.point_injOn_ofSeed z.1.sk.S rfl rfl hpt
          injection hcall with _ hA hV' hc'
          obtain rfl : pathPos J ℓ = p' := digitHash_injective hA
          obtain ⟨d', hd'⟩ := hq' (by
            rw [← hV', ← hc']
            exact (congrArg qualifies heq).trans hqual)
          rw [counter] at hd'
          have hc : c = cnt := (Prod.mk.inj (Option.some.inj hd')).1
          exact ne (by rw [hV', hc', hc])
        rcases honest_point_mem_trace natural_honestStructure hzd hf ho hoh with
          ⟨q, hq, hp⟩ | ⟨q, hq, hp⟩ | ⟨M, q, hq, hp⟩
        · have := not_digit_keyGen _ _ _ _ q hq
          rw [hp, isDigitPoint_G] at this
          cases this
        · exact hfin q (digitOk_structureOn _ _ _ q hq) hp
        · exact hfin q (digitOk_sign _ _ _ q hq) hp

end Target

end Digit

/-! ## The bound -/

/-- **The digit-hash target bound (event 5a; hop G3.4 → G4).** For an adversary of cost at most
`q`, in the run of the direct finish, the probability that the adversary wins by a digit-hash
collision with the accepted honest digit-hash call is at most `q / 2^160`. It holds in both key
modes, and the constant of this class is 1. This is the field `residual` of `ROM.Pending` at the
kind `digitCollision`. -/
theorem prEvent_residualWin_digitCollision_le {mode : Mode} {A : Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    Pr{let z ← directRun mode A}[ResidualWin .digitCollision z] ≤ q / 2 ^ 160 := by
  unfold directRun
  rw [instrumented_eq_prefix_bind]
  have h := prEvent_bind_targetHit_le (honest := Owner.honest) (tw := Digit.digitTweak)
    (tag := nodeTag) (ε := 1 / 2 ^ 160) (fun point _ v => prEvent_nodeTag_le' point v)
    (instrumentedPrefix mode Digit.directPre) (instrumentedSuffix A fun _ => pure ()) (q := q)
    (Digit.isQueryBoundP_instrumentedSuffix hA _) logged_empty
    (fun x s₁ => Digit.digitTarget (Hashes.ofTable (tableOf s₁.cache)) x.2.2.toSeeds)
    (fun z => ResidualWin .digitCollision z)
    (fun y hy z hz hres => Digit.targetHit_of_residualWin hy hz hres)
  rwa [mul_one_div] at h

end ROM
