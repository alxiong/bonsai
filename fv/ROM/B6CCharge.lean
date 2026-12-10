import ROM.B6CGames

/-!
# B6-C: the BLAKE2b budget and the BLAKE2s points of the experiment

The two facts about the queries of the experiment `xExp` that the BLAKE2b term and the BLAKE2s
term of the simulation bound need, from facts about key generation, signing and verification.

Plan: `fv/plans/stretch-b6.md` (in Lean: the proof of the simulation bound).

- `xExp_charge`: the experiment costs at most `blake2bBudget q qs` under `wtX`, for an
  adversary of cost `q` with `qs` signing queries: key generation costs `2^64`, each signing
  query `2^96`, each BLAKE2b compression of the adversary one, and the hashes of the final
  verification at most its compressions, which the adversary's cost counts.
- `xExp_good`: every honest BLAKE2s point of the experiment is a call of F, H or G of the key
  with public seed `S` (`GoodX`), if key generation, signing and verification query only such
  points (`GoodH`).
-/

open OracleSpec OracleComp ENNReal

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression
open Surface.Blake2.Word (w ofNat toUInt8 wordLE)

open PFunctor.FreeM in
/-- A query followed by a continuation is within budget `B` from the spent amount `s` when the
query's charge fits and every continuation is within `B` from the amount spent after it. -/
private theorem isChargeBound_query_bind_iff {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {c : ι → ℕ} (t : spec.Domain) (k : spec.Range t → OracleComp spec α) {B s : ℕ} :
    IsChargeBound (liftM (spec.query t) >>= k) c B s ↔
      s + c t ≤ B ∧ ∀ u, IsChargeBound (k u) c B (s + c t) :=
  Iff.rfl

open PFunctor.FreeM in
/-- With natural-number charges, a program within budget `B` from the spent amount `s` is within
budget `B - s` from nothing spent. -/
private theorem isChargeBound_sub {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} {c : ι → ℕ}
    (oa : OracleComp spec α) {B s : ℕ} (h : IsChargeBound oa c B s) :
    IsChargeBound oa c (B - s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => exact Nat.zero_le _
  | query_bind t k ih =>
    rw [isChargeBound_query_bind_iff] at h ⊢
    refine ⟨by omega, fun u => ?_⟩
    have := (ih u (h.2 u)).add_left (c t)
    rw [add_zero, show c t + (B - (s + c t)) = B - s by omega] at this
    rwa [zero_add]

/-- A query of the idealized experiment, embedded in `xSpec`, costs under `wtX` what it costs
under `wtH`. -/
theorem isChargeBound_embH (t : Games.gameSpec.Domain) :
    PFunctor.FreeM.IsChargeBound (embH t) wtX (wtH t) := by
  rcases t with n | p
  · exact ⟨(zero_add _).le, fun _ => (zero_add _).le⟩
  · exact ⟨(zero_add _).le, fun _ => (zero_add _).le⟩

/-- A program whose run through a handler makes at most `n` `p'`-queries is within the budget `n`
for the charge `wt`, if each step of the handler at `t` makes at least `wt t` `p'`-queries before
it can answer every value. -/
private theorem isChargeBound_of_simulateQ {ι ι' : Type} {spec : OracleSpec.{0, 0} ι}
    {spec' : OracleSpec.{0, 0} ι'} {p' : ι' → Prop} [DecidablePred p']
    {impl : QueryImpl spec (OracleComp spec')} {wt : ι → ℕ}
    (hstep : ∀ (t : spec.Domain) {β : Type} (k : spec.Range t → OracleComp spec' β) (n : ℕ),
      IsQueryBoundP (impl t >>= k) p' n → wt t ≤ n ∧ ∀ u, IsQueryBoundP (k u) p' (n - wt t))
    {α : Type} (oa : OracleComp spec α) {n : ℕ} (h : IsQueryBoundP (simulateQ impl oa) p' n) :
    PFunctor.FreeM.IsChargeBound oa wt n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x => exact Nat.zero_le _
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query] at h
    obtain ⟨hn, hk⟩ := hstep t _ n h
    rw [isChargeBound_query_bind_iff]
    refine ⟨by omega, fun u => ?_⟩
    have := (ih u (hk u)).add_left (wt t)
    rw [add_zero, show wt t + (n - wt t) = n by omega] at this
    rwa [zero_add]

/-- A chain of compressions over nonempty blocks `d`, followed by a continuation, makes
`d.length` compression queries before the continuation, which may then get every chaining value. -/
theorem compressBlocksWith_charge {W : Type} [Word W]
    (C : Input W → OracleComp advSpecC (Vector W 8))
    (hC : ∀ x {γ : Type} (k : Vector W 8 → OracleComp advSpecC γ) n,
      IsQueryBoundP (C x >>= k) IsCompQ n → 0 < n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - 1))
    {γ : Type} (k : Vector W 8 → OracleComp advSpecC γ) :
    ∀ (d : List (Vector W 16)) (h : Vector W 8) (t tl n : ℕ), d ≠ [] →
      IsQueryBoundP (compressBlocksWith C h t tl d >>= k) IsCompQ n →
        d.length ≤ n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - d.length)
  | [], _, _, _, _, hd, _ => absurd rfl hd
  | [di], h, t, tl, n, _, hb => by
    obtain ⟨hn, hk⟩ := hC _ k n hb
    exact ⟨by simp; omega, fun v => by simpa using hk v⟩
  | di :: e :: rest, h, t, tl, n, _, hb => by
    simp only [compressBlocksWith, bind_assoc] at hb
    obtain ⟨hn, hk⟩ := hC _ _ n hb
    obtain ⟨hn', hk'⟩ := compressBlocksWith_charge C hC k (e :: rest) _ _ _ _ (List.cons_ne_nil _ _)
      (hk (Vector.replicate 8 (Word.ofNat 0)))
    refine ⟨by simp only [List.length_cons] at hn' ⊢; omega, fun v => (hk' v).mono ?_⟩
    simp only [List.length_cons]
    omega

/-- A composed hash at `p` makes at least `midCount p` compression queries before its
continuation, which may then get every value of the hash. -/
theorem hash_charge (p : Point) {γ : Type} (k : p.Out → OracleComp advSpecC γ) (n : ℕ)
    (h : IsQueryBoundP ((Hashes.compression : Hashes (OracleComp advSpecC)).query p >>= k)
      IsCompQ n) :
    midCount p ≤ n ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (n - midCount p) := by
  have hb : ∀ (key input : Bytes) (k : Vector UInt8 64 → OracleComp advSpecC γ) (n : ℕ),
      IsQueryBoundP ((hashWith compressB 64 key input : OracleComp advSpecC _) >>= k)
        IsCompQ n →
      (blocks key input : List (Vector UInt64 16)).length - 1 ≤ n ∧
        ∀ u, IsQueryBoundP (k u) IsCompQ (n - ((blocks key input :
          List (Vector UInt64 16)).length - 1)) := by
    intro key input k n h
    simp only [hashWith, BLAKE2With, bind_assoc, pure_bind] at h
    obtain ⟨hn, hk⟩ := compressBlocksWith_charge compressB compress_bound_b _ _ _ _ _ _
      (blocks_ne_nil _ _) h
    refine ⟨by omega, fun u => ?_⟩
    have := hk (wordsOf UInt64 u.toArray)
    rw [digest_wordsOf (by decide)] at this
    exact this.mono (by omega)
  cases p with
  | blake2s input =>
    obtain ⟨-, hk⟩ := hash_bound_s input k n h
    exact ⟨Nat.zero_le _, fun u => (hk u).mono (by simp [midCount])⟩
  | blake2b input => exact hb _ input k n h
  | blake2bKey40 key input => exact hb _ input k n h
  | blake2bKey20 key input => exact hb _ input k n h

/-- The oracles of the idealized experiment answered by `composeImpl`: uniform sampling passes
through, and a hash is composed from compression queries. -/
def composeGame : QueryImpl Games.gameSpec (OracleComp advSpecC) :=
  ⟨fun t => composeImpl (.inl t)⟩

/-- A step of `composeGame` at `t` makes at least `wtH t` compression queries before its
continuation may get every value. -/
theorem composeGame_step (t : Games.gameSpec.Domain) {β : Type}
    (k : Games.gameSpec.Range t → OracleComp advSpecC β) (n : ℕ)
    (h : IsQueryBoundP (composeGame t >>= k) IsCompQ n) :
    wtH t ≤ n ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (n - wtH t) := by
  rcases t with m | p
  · rw [show composeGame (.inl m) = liftM (advSpecC.query (.inl (.inl m))) from rfl,
      isQueryBoundP_query_bind_iff] at h
    simpa [wtH, IsCompQ, Compression.isCompQuery] using h.2
  · exact hash_charge p k n h

/-- Verification with the composed primitives is verification against the oracles of the idealized
experiment, answered by `composeGame`. -/
theorem verify_compression_eq_composeGameame (pk M sig : Bytes) :
    (verify Hashes.compression pk M sig : OracleComp advSpecC Bool) =
      simulateQ composeGame (verify Hashes.oracle pk M sig) := by
  rw [(Bonsai.natural_verify pk M sig).simulateQ_oracle composeGame]
  rfl

/-- If verification with the composed primitives makes at most `n` compression queries, then
verification against the hash oracles is within the budget `n` for the charge `wtH`. -/
theorem verify_charge {pk M sig : Bytes} {n : ℕ}
    (h : IsQueryBoundP (verify Hashes.compression pk M sig : OracleComp advSpecC Bool) IsCompQ n) :
    PFunctor.FreeM.IsChargeBound (verify Hashes.oracle pk M sig : OracleComp Games.gameSpec Bool)
      wtH n := by
  rw [verify_compression_eq_composeGameame] at h
  exact isChargeBound_of_simulateQ (fun t _ k n h => composeGame_step t k n h) _ h

/-- The adversary's run with the logged signing oracle, at a query followed by a continuation: the
run of the query, then the run of the continuation with the two logs joined. -/
theorem run_simulateQ_advX_query_bind (sk : SecretKey) (t : advSpecC.Domain) {α : Type}
    (k : advSpecC.Range t → OracleComp advSpecC α) :
    runWithLoggedOracle (signX sk) (simulateQ advX (liftM (advSpecC.query t) >>= k)) =
      runWithLoggedOracle (signX sk) (advX t) >>= fun ul =>
        (fun xl => (xl.1, ul.2 ++ xl.2)) <$>
          runWithLoggedOracle (signX sk) (simulateQ advX (k ul.1)) := by
  rw [simulateQ_bind, simulateQ_spec_query, runWithLoggedOracle_def, simulateQ_bind,
    WriterT.run_bind']
  rfl

/-- **The adversary with the logged signing oracle.** Let each step of the run at an allowed query
`t` be within the charge `wt t`, and let a continuation `g'` after the run have every budget that
`g` has after the adversary. If the adversary followed by `g` is within budget `B` from the spent
amount `s` and makes only allowed queries, then the run followed by `g'` is within budget `B`
from `s` for the charge `d`. -/
theorem charge_run (sk : SecretKey) {d : xSpec.Domain → ℕ} {wt : advSpecC.Domain → ℕ}
    {P : advSpecC.Domain → Prop}
    (hstep : ∀ t, P t → PFunctor.FreeM.IsChargeBound
      (runWithLoggedOracle (signX sk) (advX t)) d (wt t))
    {α β γ : Type} {g : α → OracleComp advSpecC β}
    {g' : α × QueryLog Games.signSpec → OracleComp xSpec γ}
    (hg : ∀ z B s, PFunctor.FreeM.IsChargeBound (g z.1) wt B s →
      PFunctor.FreeM.IsChargeBound (g' z) d B s)
    (oa : OracleComp advSpecC α) {B s : ℕ}
    (h : PFunctor.FreeM.IsChargeBound (oa >>= g) wt B s)
    (hP : AllQueriesSatisfy oa P) :
    PFunctor.FreeM.IsChargeBound
      (runWithLoggedOracle (signX sk) (simulateQ advX oa) >>= g') d B s := by
  induction oa using OracleComp.inductionOn generalizing g' s with
  | pure x =>
    rw [pure_bind] at h
    have : runWithLoggedOracle (signX sk) (simulateQ advX (pure x : OracleComp advSpecC α)) =
        pure (x, []) := rfl
    rw [this, pure_bind]
    exact hg (x, []) B s h
  | query_bind t k ih =>
    rw [bind_assoc, isChargeBound_query_bind_iff] at h
    rw [allQueriesSatisfy_query_bind_iff] at hP
    rw [run_simulateQ_advX_query_bind, bind_assoc]
    have hx := (hstep t hP.1).add_left s
    rw [add_zero] at hx
    refine hx.bind_of_le h.1 fun ul s' hs' => ?_
    rw [bind_map_left]
    exact (ih ul.1 (g' := fun xl => g' (xl.1, ul.2 ++ xl.2)) (fun z B s hz => hg _ B s hz)
      (h.2 ul.1) (hP.2 ul.1)).mono_spent hs'

/-- Every program is within the budget `0` for the zero charge. -/
private theorem isChargeBound_zero {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (oa : OracleComp spec α) : PFunctor.FreeM.IsChargeBound oa (fun _ => 0) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact le_rfl
  | query_bind t k ih => exact (isChargeBound_query_bind_iff t k).2 ⟨le_rfl, ih⟩

/-- A chain of compressions makes no signing query. -/
private theorem compressBlocksWith_noSign {W : Type} [Word W]
    (C : Input W → OracleComp advSpecC (Vector W 8)) (hC : ∀ x, IsQueryBoundP (C x) IsSignQC 0) :
    ∀ (d : List (Vector W 16)) (h : Vector W 8) (t tl : ℕ),
      IsQueryBoundP (compressBlocksWith C h t tl d) IsSignQC 0
  | [], _, _, _ => isQueryBoundP_pure _ _ _
  | [_], _, _, _ => hC _
  | _ :: e :: rest, _, _, _ => isQueryBoundP_bind_zero _ _ (hC _) fun _ =>
      compressBlocksWith_noSign C hC (e :: rest) _ _ _

/-- A BLAKE2s compression makes no signing query. -/
private theorem compS_noSign (x : Input UInt32) :
    IsQueryBoundP (compressS x : OracleComp advSpecC _) IsSignQC 0 :=
  (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [IsSignQC, Compression.isSignQuery] at h

/-- A BLAKE2b compression makes no signing query. -/
private theorem compB_noSign (x : Input UInt64) :
    IsQueryBoundP (compressB x : OracleComp advSpecC _) IsSignQC 0 :=
  (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [IsSignQC, Compression.isSignQuery] at h

/-- A step of `composeGame` makes no signing query. -/
private theorem composeGame_noSign (t : Games.gameSpec.Domain) :
    IsQueryBoundP (composeGame t) IsSignQC 0 := by
  rcases t with m | p
  · rw [show composeGame (.inl m) = liftM (advSpecC.query (.inl (.inl m))) from rfl]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by
      simp [IsSignQC, Compression.isSignQuery] at h
  · have hb : ∀ (key input : Bytes), IsQueryBoundP
        (hashWith compressB 64 key input : OracleComp advSpecC _) IsSignQC 0 := fun _ _ =>
      isQueryBoundP_bind_zero _ _ (compressBlocksWith_noSign _ compB_noSign _ _ _ _)
        fun _ => isQueryBoundP_pure _ _ _
    cases p with
    | blake2s input =>
      exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_bind_zero _ _
        (compressBlocksWith_noSign _ compS_noSign _ _ _ _) fun _ => isQueryBoundP_pure _ _ _)
        fun _ => isQueryBoundP_pure _ _ _
    | blake2b input => exact hb _ input
    | blake2bKey40 key input => exact hb _ input
    | blake2bKey20 key input => exact hb _ input

/-- Verification with the composed primitives makes no signing query. -/
theorem verify_noSign (pk M sig : Bytes) :
    IsQueryBoundP (verify Hashes.compression pk M sig : OracleComp advSpecC Bool) IsSignQC 0 := by
  rw [verify_compression_eq_composeGameame, isQueryBoundP_iff_isChargeBound]
  exact isChargeBound_simulateQ (fun t => (isQueryBoundP_iff_isChargeBound _ _ _).1
    (composeGame_noSign t)) (isChargeBound_zero _)

/-- Uniform sampling of the adversary, run with the logged signing oracle, is the sampling in
`xSpec` and logs nothing. -/
theorem run_advX_unif (sk : SecretKey) (n : ℕ) :
    runWithLoggedOracle (signX sk) (advX (.inl (.inl n))) =
      (fun a => (a, [])) <$> liftM (xSpec.query (.inl n)) := by
  simp [runWithLoggedOracle_def, advX, QueryImpl.passthrough_add]

/-- A compression query of the adversary, run with the logged signing oracle, is the compression
query in `xSpec` and logs nothing. -/
theorem run_advX_comp (sk : SecretKey) (x : Compression.Query) :
    runWithLoggedOracle (signX sk) (advX (.inl (.inr x))) =
      (fun a => (a, [])) <$> liftM (xSpec.query (.inr (.inr x))) := by
  simp [runWithLoggedOracle_def, advX, QueryImpl.passthrough_add]

/-- A signing query of the adversary, run with the logged signing oracle, is the signing oracle
`signX sk` with the query and its answer logged. -/
theorem run_advX_sign (sk : SecretKey) (M : Bytes) :
    runWithLoggedOracle (signX sk) (advX (.inr M)) =
      (fun a => (a, [⟨M, a⟩])) <$> signX sk M := by
  simp [runWithLoggedOracle_def, advX, QueryImpl.passthrough_add]

/-- The signing oracle of `xSpec` at `M` is within the budget of `sign` at `M`, if every embedded
query costs at most its cost in the idealized experiment. -/
theorem signX_charge {d : xSpec.Domain → ℕ} {dH : Games.gameSpec.Domain → ℕ}
    (hd : ∀ t, PFunctor.FreeM.IsChargeBound (embH t) d (dH t)) (sk : SecretKey) (M : Bytes)
    {B : ℕ} (h : PFunctor.FreeM.IsChargeBound
      (sign Hashes.oracle sk M : OracleComp Games.gameSpec (Option Signature)) dH B) :
    PFunctor.FreeM.IsChargeBound (signX sk M) d B :=
  isChargeBound_simulateQ hd ((h.bind (B₂ := 0) fun _ =>
    PFunctor.FreeM.isChargeBound_pure _).mono (add_zero B).le)

/-- A single query is within every budget at least its charge. -/
private theorem isChargeBound_query {ι : Type} {spec : OracleSpec.{0, 0} ι} {c : ι → ℕ}
    (t : spec.Domain) {B : ℕ} (h : c t ≤ B) :
    PFunctor.FreeM.IsChargeBound (liftM (spec.query t) : OracleComp spec _) c B :=
  ⟨by rw [zero_add]; exact h, fun _ => by rw [zero_add]; exact h⟩

/-- The body of the experiment for a key whose signing oracle is within `2^96` on messages below
`2^64` bytes costs at most `q + qs * 2^96` under `wtX`, for an adversary of cost `q` with `qs`
signing queries. -/
theorem xBody_charge {A : Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs)
    (sk : SecretKey) (hsgn : ∀ M : Bytes, M.size < 2 ^ 64 →
      PFunctor.FreeM.IsChargeBound (signX sk M) wtX (2 ^ 96)) :
    PFunctor.FreeM.IsChargeBound (xBody A sk) wtX (q + qs * 2 ^ 96) := by
  let pk := sk.publicKey.encode
  let g := fun out : Bytes × Bytes =>
    (verify Hashes.compression pk out.1 out.2 : OracleComp advSpecC Bool)
  have hc : IsQueryBoundP (A.main pk >>= g) IsCompQ q := hA.comp pk
  have hs : IsQueryBoundP (A.main pk >>= g) IsSignQC (qs + 0) :=
    isQueryBoundP_bind (hA.sign pk) fun out _ => verify_noSign pk out.1 out.2
  let pC : Bool → advSpecC.Domain → Prop := fun b t =>
    (if b then Compression.isCompQuery t else Compression.isSignQuery t) = true
  have hw := isChargeBound_of_predicates pC (fun b => if b then 1 else 2 ^ 96)
    (fun b => if b then q else qs) (oa := A.main pk >>= g) fun b => by
      cases b
      · simpa [pC] using hs
      · simpa [pC] using hc
  unfold xBody
  refine charge_run sk (P := fun t => Compression.isLongSignQuery t = false) ?_ ?_ (A.main pk)
    (hw.mono ?_) ?_
  · rintro ((n | x) | M) hP
    · rw [run_advX_unif, PFunctor.FreeM.isChargeBound_map_iff']
      exact isChargeBound_query _ (Nat.zero_le _)
    · rw [run_advX_comp, PFunctor.FreeM.isChargeBound_map_iff']
      refine isChargeBound_query _ ?_
      cases x <;> simp [wtX, pC, Compression.isCompQuery, Compression.isSignQuery]
    · rw [run_advX_sign, PFunctor.FreeM.isChargeBound_map_iff']
      have hM : M.size < 2 ^ 64 := by
        change decide (signLengthBound ≤ M.size) = false at hP
        have := of_decide_eq_false hP
        simp only [signLengthBound, not_le] at this
        exact this
      exact (hsgn M hM).mono (by simp [pC, Compression.isCompQuery, Compression.isSignQuery])
  · rintro ⟨⟨M, sig⟩, signed⟩ B s h
    have hq : IsQueryBoundP (g (M, sig)) IsCompQ (B - s) := by
      rw [isQueryBoundP_iff_isChargeBound]
      refine (isChargeBound_sub _ h).mono_charge fun t => ?_
      rcases t with (n | x) | M <;>
        simp [pC, IsCompQ, Compression.isCompQuery, Compression.isSignQuery]
    have hv := isChargeBound_simulateQ isChargeBound_embH (verify_charge hq)
    have := (hv.bind (B₂ := 0) (f := fun valid =>
      (pure (valid && !signed.wasQueried M) : OracleComp xSpec Bool))
      fun _ => PFunctor.FreeM.isChargeBound_pure _).add_left s
    rw [add_zero, add_zero, Nat.add_sub_cancel' h.spent_le] at this
    exact this
  · simp
    omega
  · exact (isQueryBoundP_zero_iff _ _).1 ((hA.signLength pk).of_imp fun t ht => by simpa using ht)

/-- **The BLAKE2b budget of the experiment.** If key generation costs at most `2^64` chaining values
and a signing query on a message below `2^64` bytes at most `2^96`, then the experiment of an
adversary of cost `q` with `qs` signing queries costs at most `blake2bBudget q qs` under `wtX`:
`2^64` for key generation, `2^96` for each signing query, one for each BLAKE2b compression of
the adversary, and for each hash of the final verification its chaining values, which its
compressions bound. -/
theorem xExp_charge {mode : Mode} {A : Compression.Adversary} {q qs : ℕ}
    (hK : ∀ (K : Vector UInt8 40) (S : Node) (mode : Mode), PFunctor.FreeM.IsChargeBound
      (keyGen Hashes.oracle ⟨K⟩ S mode : OracleComp Games.gameSpec SecretKey) wtH (2 ^ 64))
    (hS : ∀ (sk : SecretKey) (M : Bytes), M.size < 2 ^ 64 → PFunctor.FreeM.IsChargeBound
      (sign Hashes.oracle sk M : OracleComp Games.gameSpec (Option Signature)) wtH (2 ^ 96))
    (hA : A.QueryBound q qs) (K : Vector UInt8 40) (S : Node) :
    PFunctor.FreeM.IsChargeBound (xExp mode A K S) wtX (blake2bBudget q qs) := by
  unfold xExp
  refine ((isChargeBound_simulateQ isChargeBound_embH (hK K S mode)).bind
    (B₂ := q + qs * 2 ^ 96) fun sk => xBody_charge hA _ fun M hM =>
      signX_charge isChargeBound_embH _ M (hS _ M hM)).mono ?_
  unfold blake2bBudget
  omega

/-- **The BLAKE2s points of the experiment.** If key generation, signing and verification query
BLAKE2s only at calls of F, H or G of the key with their public seed, then every honest BLAKE2s
query of the experiment is such a call for the public seed `S`. -/
theorem xExp_good {mode : Mode} {A : Compression.Adversary}
    (hK : ∀ (K : Vector UInt8 40) (S : Node) (mode : Mode),
      AllQueriesSatisfy (keyGen Hashes.oracle ⟨K⟩ S mode : OracleComp Games.gameSpec SecretKey)
        (GoodH S))
    (hS : ∀ (sk : SecretKey) (M : Bytes),
      AllQueriesSatisfy (sign Hashes.oracle sk M : OracleComp Games.gameSpec (Option Signature))
        (GoodH sk.S))
    (hV : ∀ (pk : PublicKey) (M sig : Bytes),
      AllQueriesSatisfy (verify Hashes.oracle pk.encode M sig : OracleComp Games.gameSpec Bool)
        (GoodH pk.S))
    (K : Vector UInt8 40) (S : Node) :
    AllQueriesSatisfy (xExp mode A K S) (GoodX S) := by
  classical
  have hemb : ∀ t, PFunctor.FreeM.IsChargeBound (embH t) (fun t => if GoodX S t then 0 else 1)
      (if GoodH S t then 0 else 1) := by
    rintro (n | p)
    · exact isChargeBound_query (spec := xSpec) _ (by simp [GoodX])
    · refine isChargeBound_query (spec := xSpec) _ (le_of_eq ?_)
      cases p <;> rfl
  rw [allQueriesSatisfy_iff_isChargeBound]
  unfold xExp
  refine (isChargeBound_simulateQ hemb ((allQueriesSatisfy_iff_isChargeBound _ _).1
    (hK K S mode))).bind (B₂ := 0) fun sk => ?_
  unfold xBody
  refine charge_run _ (P := fun _ => True) (wt := fun _ => 0)
    (g := fun out => (pure out : OracleComp advSpecC _)) ?_ ?_ (A.main _) ?_
    (allQueriesSatisfy_of_forall (fun _ => trivial) _)
  · rintro ((n | x) | M) -
    · rw [run_advX_unif, PFunctor.FreeM.isChargeBound_map_iff']
      exact isChargeBound_query _ (by simp [GoodX])
    · rw [run_advX_comp, PFunctor.FreeM.isChargeBound_map_iff']
      exact isChargeBound_query _ (by simp [GoodX])
    · rw [run_advX_sign, PFunctor.FreeM.isChargeBound_map_iff']
      exact signX_charge hemb _ M ((allQueriesSatisfy_iff_isChargeBound _ _).1 (hS _ M))
  · rintro ⟨⟨M, sig⟩, signed⟩ B s h
    have hv := isChargeBound_simulateQ hemb ((allQueriesSatisfy_iff_isChargeBound _ _).1
      (hV { sk with S := S }.publicKey M sig))
    have := (hv.bind (B₂ := 0) (f := fun valid =>
      (pure (valid && !signed.wasQueried M) : OracleComp xSpec Bool))
      fun _ => PFunctor.FreeM.isChargeBound_pure _).add_left s
    exact this.mono (by simpa using h)
  · rw [bind_pure]
    exact isChargeBound_zero _

end ROM.B6C
