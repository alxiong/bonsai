import ROM.Bridge
import ROM.Collision
import ROM.Presample

/-!
# The instrumented experiment

`Games.experiment` with the owner of every hash query recorded, and with two honest phases that
the proof may add.

Plan: `fv/plans/lean-components.md` (item 3, ghost-instrumented games);
`fv/plans/proof-direct.md` (organization of the direct finish); `fv/plans/milestones.md`
(item 2, the pilot).

- `Owner` names who issues a hash query: key generation, the phase before the adversary, the
  signing oracle, the adversary, the final verification, the completion phase. The adversary and
  the final verification are the non-honest owners: their queries are the adversary's cost.
- `instrumented mode A pre post` is the experiment over owner-tagged queries
  (`ROM.ownedSpec`), returning the transcript. `pre sk` runs after key generation and before the
  adversary, and `post t` runs after the verification of the adversary's output. Both are
  arbitrary computations over the oracles of the experiment; their queries have honest owners.
  Run against `ROM.ownedRomImpl`, the final state holds the cache and, for every cache entry, the
  owner of the query that sampled it.
- **Projection.** Erasing the owners gives the experiment with the two phases
  (`erase_instrumented`), and the phases do not change the distribution of the transcript
  (`transcriptWith_evalDistEq`). So the transcript of the instrumented run has the distribution
  of the transcript of `Games.experiment` (`instrumented_transcript_evalDistEq`), and the
  advantage is the probability that it wins (`advantage_eq_prEvent_instrumented`).
- **Consistency.** A win is a forgery under every table that agrees with the final cache
  (`forgery_of_wins_instrumented`), and a completion phase written with the specification's
  functions is settled by the final cache (`post_reads_cache`).
- **Accounting.** From `Adversary.QueryBound A q qs`: the instrumented experiment makes at most
  `q` hash queries with non-honest owners (`isQueryBoundP_instrumented`), and the signing log has
  at most `qs` entries (`signed_length_le_of_mem_support_instrumented`).
- **Honest owners.** Every point cached at the end of the phase `pre` has an honest owner in the
  final state (`exists_cache_after_pre`, `exists_cache_of_natural_pre`). A point that is first
  evaluated in the phase `post` has an honest owner only if no query of the adversary or of the
  verification sampled it before.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

/-! ## The experiment with owners -/

/-- Who issues a hash query of the experiment. -/
inductive Owner where
  /-- Key generation. -/
  | keyGen
  /-- The honest phase between key generation and the adversary. -/
  | pre
  /-- The signing oracle, answering a signing query. -/
  | sign
  /-- The adversary's own hash queries. -/
  | adversary
  /-- The verification of the adversary's output. -/
  | verify
  /-- The honest phase after the verification. -/
  | post
  deriving DecidableEq

/-- The honest owners: all but the adversary and the final verification, whose queries are the
adversary's cost (`Adversary.QueryBound`). -/
def Owner.honest : Owner → Bool
  | .adversary => false
  | .verify => false
  | _ => true

/-- The oracles of the instrumented experiment: uniform sampling and owner-tagged hash queries. -/
abbrev ownedGameSpec := unifSpec + ownedSpec Owner hashSpec

/-- The signing oracle of the key `sk`, with the signer's hash queries owned by `Owner.sign`. -/
def ownedSigningOracle (sk : SecretKey) : QueryImpl signSpec (OracleComp ownedGameSpec) :=
  ⟨fun M => tagged .sign (signingOracle sk M)⟩

/-- The adversary's queries in the instrumented experiment: its hash queries get the owner
`Owner.adversary`, and its uniform sampling and signing queries are unchanged. -/
def advTagImpl : QueryImpl (gameSpec + signSpec) (OracleComp (ownedGameSpec + signSpec)) :=
  ⟨fun
    | .inl (.inl n) => liftM ((ownedGameSpec + signSpec).query (.inl (.inl n)))
    | .inl (.inr point) =>
      liftM ((ownedGameSpec + signSpec).query (.inl (.inr (.adversary, point))))
    | .inr M => liftM ((ownedGameSpec + signSpec).query (.inr M))⟩

/-- **The instrumented experiment.** `Games.experiment` with every hash query tagged by its
owner, returning the transcript. The honest phase `pre sk` runs between key generation and the
adversary, and the honest phase `post t` runs after the verification of the adversary's output
(a completion phase). -/
def instrumented (mode : Mode) (A : Adversary) (pre : SecretKey → OracleComp gameSpec Unit)
    (post : Transcript → OracleComp gameSpec Unit) : OracleComp ownedGameSpec Transcript := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk ← tagged .keyGen (keyGen Hashes.oracle K S mode)
  tagged .pre (pre sk)
  let pk := sk.publicKey.encode
  let ((M, sig), signed) ←
    runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl (A.main pk))
  let valid ← tagged .verify (verify Hashes.oracle pk M sig)
  let t : Transcript := { K, S, sk, M, sig, signed, valid }
  tagged .post (post t)
  return t

/-- The experiment of `ROM.transcript` with the two honest phases and no owners. -/
def transcriptWith (mode : Mode) (A : Adversary) (pre : SecretKey → OracleComp gameSpec Unit)
    (post : Transcript → OracleComp gameSpec Unit) : OracleComp gameSpec Transcript := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk ← keyGen Hashes.oracle K S mode
  pre sk
  let pk := sk.publicKey.encode
  let ((M, sig), signed) ← runWithLoggedOracle (signingOracle sk) (A.main pk)
  let valid ← verify Hashes.oracle pk M sig
  let t : Transcript := { K, S, sk, M, sig, signed, valid }
  post t
  return t

/-! ## Projection -/

/-- Erasing the owners of the adversary's run with the owner-tagged signing oracle gives its run
with the signing oracle of the experiment. -/
theorem erase_adversary (sk : SecretKey) {α : Type} (oa : OracleComp (gameSpec + signSpec) α) :
    erase (runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl oa)) =
      runWithLoggedOracle (signingOracle sk) oa := by
  rw [runWithLoggedOracle_def, runWithLoggedOracle_def, ← QueryImpl.simulateQ_compose, erase,
    QueryImpl.simulateQ_writerTMapBase_run]
  congr 2
  ext t : 1
  apply WriterT.ext
  rcases t with (n | point) | M
  · simp [advTagImpl, eraseImpl]
  · simp [advTagImpl, eraseImpl]
  · have h := erase_tagged Owner.sign (signingOracle sk M)
    rw [erase] at h
    simp [advTagImpl, ownedSigningOracle, h]

/-- **Erasing the owners.** The instrumented experiment with its owners forgotten is the experiment
with the two honest phases. -/
theorem erase_instrumented (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    erase (instrumented mode A pre post) = transcriptWith mode A pre post := by
  simp [instrumented, transcriptWith, erase_adversary]

/-- A computation that runs last and whose result is dropped does not change the distribution of
the output in the random-oracle model. -/
theorem run'_bind_discard_evalDistEq {ι : Type} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ t, SampleableType (spec.Range t)] {α : Type} (oa : OracleComp (unifSpec + spec) α)
    (post : α → OracleComp (unifSpec + spec) Unit) (cache : spec.QueryCache) :
    (simulateQ spec.romImpl (oa >>= fun a => post a >>= fun _ => pure a)).run' cache =ᵈ
      (simulateQ spec.romImpl oa).run' cache := by
  simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, map_bind,
    StateT.run_pure, map_pure]
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_right _ fun z => OracleComp.EvalDistEq.bind_const _ _

/-- Without a phase before the adversary, the experiment with a completion phase is the
experiment followed by the completion. -/
theorem transcriptWith_post (mode : Mode) (A : Adversary)
    (post : Transcript → OracleComp gameSpec Unit) :
    transcriptWith mode A (fun _ => pure ()) post =
      transcript mode A >>= fun t => post t >>= fun _ => pure t := by
  simp [transcriptWith, transcript]

/-- The honest phases do not change the distribution of the transcript: the experiment with a
phase before the adversary and a completion phase has the transcript distribution of
`Games.experiment` in the random-oracle model. -/
theorem transcriptWith_evalDistEq (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    (simulateQ hashSpec.romImpl (transcriptWith mode A pre post)).run' ∅ =ᵈ
      (simulateQ hashSpec.romImpl (transcript mode A)).run' ∅ := by
  have hpre : (simulateQ hashSpec.romImpl (transcriptWith mode A pre post)).run' ∅ =ᵈ
      (simulateQ hashSpec.romImpl (transcriptWith mode A (fun _ => pure ()) post)).run' ∅ := by
    unfold transcriptWith
    refine run'_bind_congr_evalDistEq _ (fun K c => run'_bind_congr_evalDistEq _ (fun S c =>
      run'_bind_congr_evalDistEq _ (fun sk c => ?_) c) c) ∅
    simp only [pure_bind]
    exact run'_bind_const_evalDistEq (pre sk) _ c
  rw [transcriptWith_post] at hpre
  exact hpre.trans (run'_bind_discard_evalDistEq _ _ _)

/-- **Projection.** The transcript of the instrumented experiment, run against the random oracle
with owners, has the distribution of the transcript of `Games.experiment` in the random-oracle
model. Ownership and the two honest phases change no probability of an event of the
transcript. -/
theorem instrumented_transcript_evalDistEq (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    (simulateQ (ownedRomImpl Owner hashSpec)
        (instrumented mode A pre post)).run' OwnedCache.empty =ᵈ
      (simulateQ hashSpec.romImpl (transcript mode A)).run' ∅ := by
  rw [run'_simulateQ_ownedRomImpl, erase_instrumented]
  exact transcriptWith_evalDistEq mode A pre post

/-- The advantage is the probability that the transcript of the instrumented experiment wins,
measured together with the final cache and its log of owners. An event that every winning
transcript and its final state satisfy bounds the advantage. -/
theorem advantage_eq_prEvent_instrumented (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    advantage mode A =
      Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (instrumented mode A pre post)).run OwnedCache.empty}[z.1.wins = true] := by
  rw [advantage_eq_prEvent_transcript]
  have h := (instrumented_transcript_evalDistEq mode A pre post).prEvent_eq
    fun t => t.wins = true
  simp only [StateT.run'_eq, Functor.map_map] at h
  exact h.symm

/-! ## Consistency with tables -/

section Consistency

variable {mode : Mode} {A : Adversary} {pre : SecretKey → OracleComp gameSpec Unit}
  {post : Transcript → OracleComp gameSpec Unit} {cache : hashSpec.QueryCache}

/-- A transcript of the experiment with honest phases arises from five stages in sequence, each
run from the cache that the previous one left: key generation, the phase `pre`, the adversary
with its signing oracle, verification, and the phase `post`. -/
theorem exists_stages_of_mem_support_run_transcriptWith {z : Transcript × hashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ hashSpec.romImpl (transcriptWith mode A pre post)).run cache)) :
    ∃ c₁ c₁' c₂ c₃ : hashSpec.QueryCache,
      (z.1.sk, c₁) ∈ support
        ((simulateQ hashSpec.romImpl (keyGen Hashes.oracle z.1.K z.1.S mode)).run cache) ∧
      ((), c₁') ∈ support ((simulateQ hashSpec.romImpl (pre z.1.sk)).run c₁) ∧
      (((z.1.M, z.1.sig), z.1.signed), c₂) ∈ support
        ((simulateQ hashSpec.romImpl
          (runWithLoggedOracle (signingOracle z.1.sk) (A.main z.1.pk))).run c₁') ∧
      (z.1.valid, c₃) ∈ support
        ((simulateQ hashSpec.romImpl (verify Hashes.oracle z.1.pk z.1.M z.1.sig)).run c₂) ∧
      ((), z.2) ∈ support ((simulateQ hashSpec.romImpl (post z.1)).run c₃) := by
  unfold transcriptWith at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff, simulateQ_romImpl_liftM_run,
    support_map, Set.mem_image] at hz
  obtain ⟨_, ⟨K, -, rfl⟩, _, ⟨S, -, rfl⟩, ⟨sk, c₁⟩, hk, ⟨_, c₁'⟩, hp, ⟨⟨⟨M, sig⟩, signed⟩, c₂⟩,
    ha, ⟨valid, c₃⟩, hv, ⟨_, c₄⟩, hpost, rfl⟩ := hz
  exact ⟨c₁, c₁', c₂, c₃, hk, hp, ha, hv, hpost⟩

/-- **A run of the experiment with honest phases evaluates only points of its final cache.** With
the hash functions read from the final cache `z.2`: key generation returns the key of the
transcript, `sign` returns every answer of the signing oracle, and `verify` returns the verdict of
the transcript. -/
theorem transcriptWith_reads_cache {z : Transcript × hashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ hashSpec.romImpl (transcriptWith mode A pre post)).run cache)) :
    keyGen (Hashes.ofCache z.2) z.1.K z.1.S mode = some z.1.sk ∧
    (∀ e ∈ z.1.signed,
      (·.map Signature.encode) <$> sign (Hashes.ofCache z.2) z.1.sk e.1 = some e.2) ∧
    verify (Hashes.ofCache z.2) z.1.pk z.1.M z.1.sig = some z.1.valid := by
  obtain ⟨c₁, c₁', c₂, c₃, hk, hp, ha, hv, hpost⟩ :=
    exists_stages_of_mem_support_run_transcriptWith hz
  have h₃ : c₃ ≤ z.2 := le_snd_of_mem_support_run_romImpl _ hpost
  have h₂ : c₂ ≤ c₃ := le_snd_of_mem_support_run_romImpl _ hv
  have h₁' : c₁' ≤ c₂ := le_snd_of_mem_support_run_romImpl _ ha
  have h₁ : c₁ ≤ c₁' := le_snd_of_mem_support_run_romImpl _ hp
  refine ⟨?_, fun e he => ?_, ?_⟩
  · exact (natural_keyGen _ _ _).ofCache_mono (h₁.trans (h₁'.trans (h₂.trans h₃)))
      ((natural_keyGen _ _ _).ofCache_of_mem_support_run hk)
  · obtain ⟨s₁, s₂, -, hs₂, hmem⟩ :=
      QueryImpl.exists_le_mem_support_run_of_mem_log_add_withLogging hashSpec.romImpl
        (fun ob _ _ h => le_snd_of_mem_support_run_romImpl ob h)
        (signingOracle z.1.sk) (A.main z.1.pk) ha he
    have hsign : signingOracle z.1.sk e.1 =
        (·.map Signature.encode) <$> sign Hashes.oracle z.1.sk e.1 := by
      simp [signingOracle]
    rw [hsign] at hmem
    exact (natural_signingOracle _ _).ofCache_mono (hs₂.trans (h₂.trans h₃))
      ((natural_signingOracle _ _).ofCache_of_mem_support_run hmem)
  · exact (natural_verify _ _ _).ofCache_mono h₃
      ((natural_verify _ _ _).ofCache_of_mem_support_run hv)

/-- A completion phase that is a specification-style computation is settled by the final
cache. -/
theorem post_reads_cache {g : Transcript → (m : Type → Type) → [Monad m] → Hashes m → m Unit}
    (hg : ∀ t, Natural (g t)) {z : Transcript × hashSpec.QueryCache}
    (hz : z ∈ support ((simulateQ hashSpec.romImpl
      (transcriptWith mode A pre fun t => g t (OracleComp gameSpec) Hashes.oracle)).run cache)) :
    g z.1 Option (Hashes.ofCache z.2) = some () := by
  obtain ⟨c₁, c₁', c₂, c₃, -, -, -, -, hpost⟩ := exists_stages_of_mem_support_run_transcriptWith hz
  exact (hg _).ofCache_of_mem_support_run hpost

/-- The transcript and the final cache of a run of the instrumented experiment are those of a
run of the experiment with honest phases in the random-oracle model. -/
theorem mem_support_run_transcriptWith {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A pre post)).run OwnedCache.empty)) :
    (z.1, z.2.cache) ∈ support
      ((simulateQ hashSpec.romImpl (transcriptWith mode A pre post)).run ∅) := by
  rw [← erase_instrumented,
    ← show (OwnedCache.empty : OwnedCache Owner hashSpec).cache = ∅ from rfl,
    ← map_run_simulateQ_ownedRomImpl, support_map]
  exact ⟨z, hz, rfl⟩

/-- **A win of the instrumented experiment is a forgery against every table that extends the
final cache.** If the adversary wins a run with final state `z.2`, then for every table `f` that
agrees with the cache of `z.2`, in the deterministic specification with the hash functions of `f`:
the adversary's output verifies under the public key that key generation gives from `K` and `S`,
its message differs from every signing query, and every signing answer is the answer of `sign`
under that key. This is `forgery_of_wins` for the experiment with ownership and honest phases. -/
theorem forgery_of_wins_instrumented {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A pre post)).run OwnedCache.empty))
    (hwin : z.1.wins = true) {f : QueryImpl hashSpec Id} (hf : z.2.cache.AgreesWithFn f) :
    let sk := (keyGen (Hashes.ofTable f) z.1.K z.1.S mode).run
    (verify (Hashes.ofTable f) sk.publicKey.encode z.1.M z.1.sig).run = true ∧
    ∀ e ∈ z.1.signed, e.1 ≠ z.1.M ∧
      (sign (Hashes.ofTable f) sk e.1).run.map Signature.encode = e.2 := by
  obtain ⟨hk, hs, hv⟩ := transcriptWith_reads_cache (mem_support_run_transcriptWith hz)
  have hk' := (natural_keyGen _ _ _).ofTable_of_ofCache hk hf
  have hv' := (natural_verify _ _ _).ofTable_of_ofCache hv hf
  simp only [Transcript.wins, Bool.and_eq_true, Bool.not_eq_true',
    QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not, List.mem_map,
    not_exists, not_and] at hwin
  rw [hk']
  exact ⟨hv'.trans hwin.1, fun e he =>
    ⟨hwin.2 e he, (natural_signingOracle _ _).ofTable_of_ofCache (hs e he) hf⟩⟩

end Consistency

/-! ## Query accounting -/

section Accounting

/-- The hash queries with a non-honest owner, among the queries of the tagged adversary. -/
def IsOtherAdvQuery : (ownedGameSpec + signSpec).Domain → Prop
  | .inl t => IsOtherQuery Owner.honest t
  | .inr _ => False

instance : DecidablePred IsOtherAdvQuery := by
  rintro (_ | _) <;> unfold IsOtherAdvQuery <;> infer_instance

/-- The tagged adversary makes at most as many adversary-owned hash queries as the adversary makes
hash queries. -/
theorem isQueryBoundP_advTagImpl {α : Type} {oa : OracleComp (gameSpec + signSpec) α} {n : ℕ}
    (h : IsQueryBoundP oa (isHashQuery · = true) n) :
    IsQueryBoundP (simulateQ advTagImpl oa) IsOtherAdvQuery n := by
  refine h.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_) <;>
    rcases t with (n | point) | M <;>
    first
      | exact absurd rfl ht
      | exact absurd ht Bool.false_ne_true
      | exact (isQueryBoundP_query_iff _ _ _).mpr (by simp [IsOtherAdvQuery, IsOtherQuery])

/-- Tagging does not change the number of signing queries. -/
theorem isQueryBoundP_advTagImpl_sign {α : Type} {oa : OracleComp (gameSpec + signSpec) α}
    {n : ℕ} (h : IsQueryBoundP oa (isSignQuery · = true) n) :
    IsQueryBoundP (simulateQ advTagImpl oa) (fun t => t.isRight = true) n := by
  refine h.simulateQ_of_step (fun t ht => ?_) (fun t ht => ?_) <;>
    rcases t with (n | point) | M <;>
    first
      | exact absurd rfl ht
      | exact absurd ht Bool.false_ne_true
      | exact (isQueryBoundP_query_iff _ _ _).mpr (by simp)

/-- Answering the signing queries with the owner-tagged signing oracle adds no hash query with a
non-honest owner. -/
theorem isQueryBoundP_runWithLoggedOracle (sk : SecretKey) {α : Type}
    {oa : OracleComp (ownedGameSpec + signSpec) α} {n : ℕ}
    (h : IsQueryBoundP oa IsOtherAdvQuery n) :
    IsQueryBoundP (runWithLoggedOracle (ownedSigningOracle sk) oa)
      (IsOtherQuery Owner.honest) n := by
  rw [runWithLoggedOracle_def]
  refine h.simulateQ_run_writerT_of_step (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with t | M
    · simp
    · exact ht.elim
  · rcases t with t | M
    · have : ¬ IsOtherQuery Owner.honest t := ht
      simp [this]
    · rw [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply]
      exact isQueryBoundP_bind_zero _ _
        (isQueryBoundP_tagged_of_honest Owner.honest rfl _) fun _ => isQueryBoundP_pure _ _ _

/-- A computation of the experiment that the adversary runs itself has the adversary as the owner
of its hash queries. -/
theorem simulateQ_advTagImpl_liftM {α : Type} (oa : OracleComp gameSpec α) :
    simulateQ advTagImpl (liftM oa : OracleComp (gameSpec + signSpec) α) =
      liftM (tagged Owner.adversary oa) := by
  change simulateQ advTagImpl (simulateQ ⟨fun t => liftM (gameSpec.query t)⟩ oa) =
    simulateQ ⟨fun t => liftM (ownedGameSpec.query t)⟩
      (simulateQ (tagImpl hashSpec Owner.adversary) oa)
  rw [QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl),
    QueryImpl.simulateQ_simulateQ_eq_mk_of_apply (fun _ => rfl)]
  congr 2
  funext t
  rcases t with n | point
  · change simulateQ advTagImpl (liftM ((gameSpec + signSpec).query (.inl (.inl n)))) = _
    rw [simulateQ_spec_query]
    rfl
  · change simulateQ advTagImpl (liftM ((gameSpec + signSpec).query (.inl (.inr point)))) = _
    rw [simulateQ_spec_query]
    rfl

/-- A computation of the ambient oracles, lifted past a logged oracle, runs unchanged and logs
nothing. -/
theorem run_simulateQ_passthrough_add_liftM {ι κ : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec κ} (impl : QueryImpl spec' (WriterT (QueryLog spec') (OracleComp spec)))
    {α : Type} (oa : OracleComp spec α) :
    (simulateQ (spec.passthrough + impl) (liftM oa : OracleComp (spec + spec') α)).run =
      (fun x => (x, [])) <$> oa := by
  rw [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftM_left]
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t f ih => simp [ih, map_bind]

/-- A run with a logged oracle, followed by a computation of the ambient oracles: the log is that
of the first part. -/
theorem runWithLoggedOracle_bind_liftM {ι κ : Type} {spec : OracleSpec ι} {spec' : OracleSpec κ}
    (impl : QueryImpl spec' (OracleComp spec)) {α β : Type} (oa : OracleComp (spec + spec') α)
    (ob : α → OracleComp spec β) :
    runWithLoggedOracle impl (oa >>= fun a => liftM (ob a)) =
      runWithLoggedOracle impl oa >>= fun z => (fun b => (b, z.2)) <$> ob z.1 := by
  simp only [runWithLoggedOracle_def, simulateQ_bind, WriterT.run_bind',
    run_simulateQ_passthrough_add_liftM, Functor.map_map]
  refine bind_congr fun z => ?_
  simp

/-- A prefix without `p`-queries does not change a `p`-bound. -/
theorem isQueryBoundP_zero_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {p : ι → Prop} [DecidablePred p] {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {n : ℕ} (h : IsQueryBoundP oa p 0) (h' : ∀ x, IsQueryBoundP (ob x) p n) :
    IsQueryBoundP (oa >>= ob) p n := by
  simpa using isQueryBoundP_bind h fun x _ => h' x

/-- A continuation without `p`-queries does not change a `p`-bound. -/
theorem isQueryBoundP_bind_zero_right {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {p : ι → Prop} [DecidablePred p] {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {n : ℕ} (h : IsQueryBoundP oa p n) (h' : ∀ x, IsQueryBoundP (ob x) p 0) :
    IsQueryBoundP (oa >>= ob) p n := by
  simpa using isQueryBoundP_bind h fun x _ => h' x

/-- `IsQueryBoundP.bind_mono_right` for continuations with different result types. -/
theorem isQueryBoundP_bind_mono_right {ι : Type} {spec : OracleSpec ι} {α β γ : Type}
    {p : ι → Prop} [DecidablePred p] {oa : OracleComp spec α} {f : α → OracleComp spec β}
    {g : α → OracleComp spec γ} {n : ℕ} (h : IsQueryBoundP (oa >>= f) p n)
    (hfg : ∀ x ∈ support oa, ∀ m, IsQueryBoundP (f x) p m → IsQueryBoundP (g x) p m) :
    IsQueryBoundP (oa >>= g) p n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
    rw [pure_bind] at h ⊢
    exact hfg a (by simp) n h
  | query_bind t k ih =>
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h ⊢
    exact ⟨h.1, fun u ↦ ih u (h.2 u) fun x hx ↦
      hfg x ((mem_support_bind_iff _ _ _).2 ⟨u, by simp, hx⟩)⟩

/-- The adversary with its signing oracle, followed by the verification of its output and any
computation without non-honest queries, makes at most as many non-honest hash queries as the
adversary's cost. -/
theorem isQueryBoundP_adversary_verify {A : Adversary} {pk : Bytes} {q : ℕ}
    (hA : IsQueryBoundP (A.forgeAndVerify pk) (isHashQuery · = true) q) (sk : SecretKey)
    {β : Type} (rest : (Bytes × Bytes) × QueryLog signSpec → Bool → OracleComp ownedGameSpec β)
    (hrest : ∀ z valid, IsQueryBoundP (rest z valid) (IsOtherQuery Owner.honest) 0) :
    IsQueryBoundP
      (runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl (A.main pk)) >>=
        fun z => tagged Owner.verify (verify Hashes.oracle pk z.1.1 z.1.2) >>= rest z)
      (IsOtherQuery Owner.honest) q := by
  have h1 := isQueryBoundP_runWithLoggedOracle sk (isQueryBoundP_advTagImpl hA)
  have h2 : simulateQ advTagImpl (A.forgeAndVerify pk) =
      simulateQ advTagImpl (A.main pk) >>= fun out =>
        liftM (tagged Owner.adversary
          (verify Hashes.oracle pk out.1 out.2 : OracleComp gameSpec Bool)) := by
    rw [Adversary.forgeAndVerify, simulateQ_bind]
    refine bind_congr fun out => ?_
    rw [← simulateQ_advTagImpl_liftM, (natural_verify pk out.1 out.2).liftM_adversary]
  rw [h2, runWithLoggedOracle_bind_liftM] at h1
  refine isQueryBoundP_bind_mono_right h1 fun z _ m hm => ?_
  rw [isQueryBoundP_map_iff, isQueryBoundP_tagged_iff _ rfl] at hm
  exact isQueryBoundP_bind_zero_right
    ((isQueryBoundP_tagged_iff Owner.honest (o := Owner.verify) rfl _ m).mpr hm) (hrest z)

/-- **Hash-query accounting.** If the adversary has cost at most `q`, the instrumented experiment
makes at most `q` hash queries with non-honest owners: the adversary's own and those of the final
verification. -/
theorem isQueryBoundP_instrumented {A : Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (mode : Mode) (pre : SecretKey → OracleComp gameSpec Unit)
    (post : Transcript → OracleComp gameSpec Unit) :
    IsQueryBoundP (instrumented mode A pre post) (IsOtherQuery Owner.honest) q := by
  unfold instrumented
  refine isQueryBoundP_zero_bind (isQueryBoundP_liftM_isOther _ _) fun K => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_liftM_isOther _ _) fun S => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun sk => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun _ => ?_
  exact isQueryBoundP_adversary_verify (hA.hash _) sk _ fun z valid =>
    isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun _ =>
      isQueryBoundP_pure _ _ _

/-- A run with a logged oracle of a computation that makes at most `n` queries to that oracle
leaves a log of at most `n` entries. -/
theorem length_log_le_of_mem_support_runWithLoggedOracle {ι κ : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec κ} (impl : QueryImpl spec' (OracleComp spec)) {α : Type}
    {oa : OracleComp (spec + spec') α} {n : ℕ}
    (h : IsQueryBoundP oa (fun t => t.isRight = true) n) {z : α × QueryLog spec'}
    (hz : z ∈ support (runWithLoggedOracle impl oa)) : z.2.length ≤ n := by
  induction oa using OracleComp.inductionOn generalizing n z with
  | pure x =>
    simp only [runWithLoggedOracle_def, simulateQ_pure, WriterT.run_pure', support_pure,
      Set.mem_singleton_iff] at hz
    simp [hz]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [runWithLoggedOracle_def, simulateQ_bind, simulateQ_spec_query, WriterT.run_bind',
      mem_support_bind_iff] at hz
    obtain ⟨⟨u, w₁⟩, h₁, h₂⟩ := hz
    simp only [support_map, Set.mem_image] at h₂
    obtain ⟨⟨a, w₂⟩, h₂, rfl⟩ := h₂
    have hw₂ := ih u (h.2 u) h₂
    rcases t with t | t
    · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        WriterT.run_monadLift', support_map, Set.mem_image, Prod.mk.injEq] at h₁
      obtain ⟨_, -, -, rfl⟩ := h₁
      simpa using hw₂
    · rw [QueryImpl.passthrough_add, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply,
        mem_support_bind_iff] at h₁
      obtain ⟨v, -, h₁⟩ := h₁
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h₁
      obtain ⟨-, rfl⟩ := h₁
      have hn : 0 < n := h.1.resolve_left (by simp)
      simp only [Sum.isRight_inr, ↓reduceIte] at hw₂
      simp only [Prod.map_snd, List.length_append, List.length_singleton]
      omega

/-- **Signing-query accounting.** If the adversary makes at most `qs` signing queries, the signing
log of every transcript of the instrumented experiment has at most `qs` entries. -/
theorem signed_length_le_of_mem_support_instrumented {A : Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) {mode : Mode} {pre : SecretKey → OracleComp gameSpec Unit}
    {post : Transcript → OracleComp gameSpec Unit} {t : Transcript}
    (ht : t ∈ support (instrumented mode A pre post)) : t.signed.length ≤ qs := by
  unfold instrumented at ht
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
  obtain ⟨K, -, S, -, sk, -, _, -, ⟨⟨M, sig⟩, signed⟩, hadv, valid, -, _, -, rfl⟩ := ht
  exact length_log_le_of_mem_support_runWithLoggedOracle _
    (isQueryBoundP_advTagImpl_sign (hA.sign _)) hadv

end Accounting

/-! ## The phase before the adversary -/

section Prefix

/-- The instrumented experiment up to the end of the phase `pre`: the key material. -/
def instrumentedPrefix (mode : Mode) (pre : SecretKey → OracleComp gameSpec Unit) :
    OracleComp ownedGameSpec (Vector UInt8 40 × Node × SecretKey) := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk ← tagged .keyGen (keyGen Hashes.oracle K S mode)
  tagged .pre (pre sk)
  return (K, S, sk)

/-- The instrumented experiment from the adversary on, for the key material `x`. -/
def instrumentedSuffix (A : Adversary) (post : Transcript → OracleComp gameSpec Unit)
    (x : Vector UInt8 40 × Node × SecretKey) : OracleComp ownedGameSpec Transcript := do
  let pk := x.2.2.publicKey.encode
  let ((M, sig), signed) ←
    runWithLoggedOracle (ownedSigningOracle x.2.2) (simulateQ advTagImpl (A.main pk))
  let valid ← tagged .verify (verify Hashes.oracle pk M sig)
  let t : Transcript := { K := x.1, S := x.2.1, sk := x.2.2, M, sig, signed, valid }
  tagged .post (post t)
  return t

/-- The instrumented experiment is its part up to the phase `pre` followed by the rest. -/
theorem instrumented_eq_prefix_bind (mode : Mode) (A : Adversary)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    instrumented mode A pre post = instrumentedPrefix mode pre >>= instrumentedSuffix A post := by
  simp [instrumented, instrumentedPrefix, instrumentedSuffix]

/-- Up to the end of the phase `pre`, no hash query has a non-honest owner. -/
theorem isQueryBoundP_instrumentedPrefix (mode : Mode)
    (pre : SecretKey → OracleComp gameSpec Unit) :
    IsQueryBoundP (instrumentedPrefix mode pre) (IsOtherQuery Owner.honest) 0 := by
  unfold instrumentedPrefix
  refine isQueryBoundP_zero_bind (isQueryBoundP_liftM_isOther _ _) fun K => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_liftM_isOther _ _) fun S => ?_
  refine isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun sk => ?_
  exact isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun _ =>
    isQueryBoundP_pure _ _ _

variable {mode : Mode} {A : Adversary} {pre : SecretKey → OracleComp gameSpec Unit}
  {post : Transcript → OracleComp gameSpec Unit}

/-- **Points sampled before the adversary runs have honest owners.** For a run of the
instrumented experiment with transcript `z.1` and final state `z.2`, let `c` be the cache at the
end of the phase `pre`. The phase `pre` for the key of the transcript ran to `c` from an earlier
cache, `c` is part of the final cache, and every point of `c` is logged in the final state with
an honest owner. -/
theorem exists_cache_after_pre {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A pre post)).run OwnedCache.empty)) :
    ∃ c c₁ : hashSpec.QueryCache,
      ((), c) ∈ support ((simulateQ hashSpec.romImpl (pre z.1.sk)).run c₁) ∧ c ≤ z.2.cache ∧
        ∀ point, (c point).isSome = true → ∃ o : Owner, o.honest = true ∧ (o, point) ∈ z.2.log := by
  rw [instrumented_eq_prefix_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨x, s₁⟩, h₁, h₂⟩ := hz
  have hsk : z.1.sk = x.2.2 := by
    have h := mem_support_of_mem_support_simulateQ_run _ _ _ h₂
    simp only [instrumentedSuffix, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    rw [h]
  have hcov : s₁.Covered := covered_of_mem_support_run _ covered_empty h₁
  have hhon := honest_of_otherCount_eq_zero Owner.honest (Nat.le_zero.mp
    (otherCount_le_of_mem_support_run Owner.honest (isQueryBoundP_instrumentedPrefix mode pre)
      OwnedCache.empty h₁))
  obtain ⟨hlog, hcache⟩ := le_of_mem_support_run _ h₂
  have hplain : (x, s₁.cache) ∈ support
      ((simulateQ hashSpec.romImpl (erase (instrumentedPrefix mode pre))).run ∅) := by
    rw [← show (OwnedCache.empty : OwnedCache Owner hashSpec).cache = ∅ from rfl,
      ← map_run_simulateQ_ownedRomImpl, support_map]
    exact ⟨(x, s₁), h₁, rfl⟩
  simp only [instrumentedPrefix, erase_bind, erase_liftM, erase_tagged, erase_pure,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure, StateT.run_pure,
    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hplain
  obtain ⟨_, -, _, -, ⟨sk, c₁⟩, -, ⟨_, c⟩, hpre, ⟨-, -, rfl⟩, rfl⟩ := hplain
  rw [hsk]
  exact ⟨_, c₁, hpre, hcache, fun point hp =>
    let ⟨o, ho⟩ := hcov point hp
    ⟨o, hhon _ ho, hlog.subset ho⟩⟩

/-- **A phase before the adversary that evaluates the honest structure gives it honest owners.**
Let the phase `pre` be a specification-style computation `g sk`, natural in the monad. For a run
of the instrumented experiment there is a cache `c`, part of the final cache, that settles
`g sk` for the key of the transcript, and all of whose points are logged in the final state with
an honest owner. So every point that `g sk` evaluates is sampled by an honest owner. -/
theorem exists_cache_of_natural_pre
    {g : SecretKey → (m : Type → Type) → [Monad m] → Hashes m → m Unit}
    (hg : ∀ sk, Natural (g sk)) {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A (fun sk => g sk (OracleComp gameSpec) Hashes.oracle) post)).run
        OwnedCache.empty)) :
    ∃ c : hashSpec.QueryCache, c ≤ z.2.cache ∧ g z.1.sk Option (Hashes.ofCache c) = some () ∧
      ∀ point, (c point).isSome = true → ∃ o : Owner, o.honest = true ∧ (o, point) ∈ z.2.log := by
  obtain ⟨c, c₁, hpre, hle, hown⟩ := exists_cache_after_pre hz
  exact ⟨c, hle, (hg _).ofCache_of_mem_support_run hpre, hown⟩

end Prefix

end ROM
