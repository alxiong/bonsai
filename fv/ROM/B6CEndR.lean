import ROM.B6CGames
import ROM.Presample

/-!
# B6-C: the compression experiment as a run of `implR`

The compression experiment is the experiment of the proof `xExp` under the handler `implR`, run
from the table that holds the presampled chaining values of BLAKE2s for the first blocks of
`firstBlocks S`.

Plan: `fv/plans/stretch-b6.md` (in Lean: the proof of the simulation bound).

- `experiment_eq_rhoR`: `Compression.experiment` is the sampling of `K` and `S`, then `xExp`
  with the honest hashes composed from compressions (`rhoR`). Key generation, the signing oracle
  and the verification commute with the handlers (naturality), and the adversary's logged
  signing oracle is pushed through the base monad of the log.
- `viewR_nil`, `viewR_cons`, `viewR_firstQ`: from the empty table, `viewR pre ∅` holds exactly
  the compressions of the first blocks of `pre` over the initial state of BLAKE2s-256, with
  their values in `pre` (first match), and nothing else.
- `presample_firstBlocks_evalDistEq`: sampling the chaining values of distinct first blocks in
  advance and running from the table `viewR` of them has the output distribution of the run from
  the empty table.
- `advantage_eq_implR`: the advantage in the compression experiment is the probability that
  `xExp` under `implR` wins from the presampled table.
-/

open OracleSpec OracleComp ENNReal

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression
open Surface.Blake2.Word (w ofNat toUInt8 wordLE)
open Bonsai

/-- The hash functions of the handler `rhoR ∘ₛ embH` are the primitives composed from
compressions. -/
theorem ofImpl_hashPart_rhoR_embH :
    Hashes.ofImpl (hashPart (rhoR ∘ₛ embH)) =
      (Hashes.compression : Hashes (OracleComp Compression.gameSpec)) := by
  simp only [Hashes.ofImpl, hashPart, QueryImpl.apply_compose, embH, honQ, simulateQ_spec_query]
  rfl

/-- Key generation from the public seed `S` returns a key whose public seed is `S`. -/
theorem keyGen_with_S {m : Type → Type} [Monad m] [LawfulMonad m] (H : Hashes m)
    (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    keyGen H ⟨K⟩ S mode = (fun sk => { sk with S := S }) <$> keyGen H ⟨K⟩ S mode := by
  simp [keyGen]

/-- A specification function with its hash evaluations as queries to the hash oracles of
`xSpec`, composed from compressions by `rhoR`, is the function with the composed primitives. -/
theorem simulateQ_rhoR_embH {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g) :
    simulateQ rhoR (simulateQ embH (g (OracleComp Games.gameSpec) Hashes.oracle)) =
      g (OracleComp Compression.gameSpec) Hashes.compression := by
  rw [← QueryImpl.simulateQ_compose, hg.simulateQ_oracle, ofImpl_hashPart_rhoR_embH]

/-- The adversary run with the signing oracle `signX` and the oracles `advX`, composed from
compressions by `rhoR`, is the adversary run with the signing oracle of the compression
experiment. -/
theorem simulateQ_rhoR_adversary (sk : SecretKey) {α : Type}
    (oa : OracleComp advSpecC α) :
    simulateQ rhoR (runWithLoggedOracle (signX sk) (simulateQ advX oa)) =
      runWithLoggedOracle (Compression.signingOracle sk) oa := by
  rw [runWithLoggedOracle_def, runWithLoggedOracle_def, ← QueryImpl.simulateQ_compose,
    QueryImpl.simulateQ_writerTMapBase_run]
  congr 2
  ext t : 1
  apply WriterT.ext
  rcases t with (n | x) | M
  · simp [advX, rhoR]
  · simp [advX, rhoR]
  · have h := simulateQ_rhoR_embH (natural_sign sk M)
    simp [advX, signX, Games.signingOracle, Compression.signingOracle, h]

/-- **The experiment.** The compression experiment samples `K` and `S` and runs `xExp` with the
honest hashes composed from compressions. -/
theorem experiment_eq_rhoR (mode : Mode) (A : Compression.Adversary) :
    Compression.experiment mode A = (do
      let K ← $ᵗ Vector UInt8 40
      let S ← $ᵗ Node
      simulateQ rhoR (xExp mode A K S)) := by
  unfold Compression.experiment xExp xBody
  refine bind_congr fun K => bind_congr fun S => ?_
  have hk := simulateQ_rhoR_embH (natural_keyGen ⟨K⟩ S mode)
  simp only [simulateQ_bind, hk]
  conv_lhs => rw [keyGen_with_S]
  simp only [bind_map_left]
  refine bind_congr fun sk => ?_
  simp only [simulateQ_rhoR_adversary, simulateQ_pure]
  refine bind_congr fun z => ?_
  rw [simulateQ_rhoR_embH (natural_verify _ _ _)]

/-- The compression query of a first block over the initial state of BLAKE2s-256. -/
def firstQ (b : Vector UInt32 16) : Compression.Query :=
  .blake2s ⟨initState 0 32, b, counter 64, false⟩

/-- From the empty table, `viewR pre` at a BLAKE2s compression is the value in `pre` of its
block if it is a first block over the initial state of BLAKE2s-256, and nothing otherwise. -/
theorem viewR_empty_blake2s (pre : List (Vector UInt32 16 × Vector UInt32 8))
    (y : Input UInt32) :
    viewR pre ∅ (.blake2s y) =
      if y.h = initState 0 32 ∧ y.t = counter 64 ∧ y.f = false then pre.lookup y.m else none := by
  simp only [viewR, QueryCache.ofFn_apply, QueryCache.empty_apply]
  split_ifs
  · split
    · next h => exact h.symm
    · next h => exact h.symm
  · (repeat' split) <;> rfl
  · rfl

/-- From the empty table, `viewR pre` holds no BLAKE2b compression. -/
theorem viewR_empty_blake2b (pre : List (Vector UInt32 16 × Vector UInt32 8))
    (y : Input UInt64) : viewR pre ∅ (.blake2b y) = none := by
  simp only [viewR, QueryCache.ofFn_apply, QueryCache.empty_apply]
  split_ifs <;> (repeat' split) <;> first | rfl | exact ite_self _

/-- From the empty table and without presampled values, `viewR` is the empty table. -/
theorem viewR_nil : viewR [] ∅ = ∅ := by
  ext x : 1
  rcases x with y | y
  · rw [viewR_empty_blake2s]
    split_ifs <;> rfl
  · exact viewR_empty_blake2b _ _

/-- From the empty table, `viewR pre` at the compression of a first block is the value of the
block in `pre`. -/
theorem viewR_firstQ (pre : List (Vector UInt32 16 × Vector UInt32 8)) (b : Vector UInt32 16) :
    viewR pre ∅ (firstQ b) = pre.lookup b := by
  refine (viewR_empty_blake2s pre _).trans ?_
  simp only [and_self, ite_true]
  rfl

/-- From the empty table, one more presampled value is one more entry of `viewR`: the compression
of its first block. -/
theorem viewR_cons (b : Vector UInt32 16) (v : Vector UInt32 8)
    (pre : List (Vector UInt32 16 × Vector UInt32 8)) :
    viewR ((b, v) :: pre) ∅ = (viewR pre ∅).cacheQuery (firstQ b) v := by
  ext x : 1
  by_cases hx : x = firstQ b
  · subst hx
    refine (viewR_firstQ _ _).trans (Eq.trans ?_ (QueryCache.cacheQuery_self _ _ _).symm)
    simp only [List.lookup_cons, beq_self_eq_true]
    rfl
  · refine Eq.trans ?_ (QueryCache.cacheQuery_of_ne _ _ hx).symm
    rcases x with y | y
    · rw [viewR_empty_blake2s, viewR_empty_blake2s]
      split_ifs with hy
      · have hm : y.m ≠ b := by
          rintro rfl
          obtain ⟨h1, h2, h3⟩ := hy
          exact hx (by cases y; simp_all [firstQ])
        simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hm]
        rfl
      · rfl
    · rw [viewR_empty_blake2b, viewR_empty_blake2b]

/-- A block that is not in `l` has no value in `l.zip vals`. -/
theorem lookup_zip_eq_none {b : Vector UInt32 16} :
    ∀ {l : List (Vector UInt32 16)} (vals : List (Vector UInt32 8)), b ∉ l →
      (l.zip vals).lookup b = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: l, v :: vals, hb => by
    have hbc : b ≠ c := fun h => hb (h ▸ List.mem_cons_self)
    simp only [List.zip_cons_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr hbc]
    exact lookup_zip_eq_none vals (fun h => hb (List.mem_cons_of_mem _ h))

/-- **Presampling.** For distinct first blocks `l`, sampling their chaining values in advance
and running from the table `viewR` of them has the output distribution of the run from the
empty table. -/
theorem presample_firstBlocks_evalDistEq {α : Type} (ob : OracleComp Compression.gameSpec α) :
    ∀ (l : List (Vector UInt32 16)), l.Nodup →
      (sampleList (Vector UInt32 8) l.length >>= fun vals =>
        (simulateQ compSpec.romImpl ob).run' (viewR (l.zip vals) ∅)) =ᵈ
      (simulateQ compSpec.romImpl ob).run' ∅
  | [], _ => by
    simp only [List.length_nil, sampleList, pure_bind, List.zip_nil_left, viewR_nil]
    exact EvalDistEq.rfl
  | b :: l, hl => by
    rw [List.nodup_cons] at hl
    simp only [List.length_cons, sampleList, bind_assoc, pure_bind, List.zip_cons_cons, viewR_cons]
    refine (EvalDistEq.bind_right _ fun vals => ?_).trans
      (presample_firstBlocks_evalDistEq ob l hl.2)
    refine ROM.presample_point_evalDistEq ob (firstQ b) _ ?_
    exact (viewR_firstQ _ _).trans (lookup_zip_eq_none vals hl.1)

/-- The compositions of `rhoR`, answered by the lazily sampled compression function, are the
handler `implR`. -/
theorem simulateQ_romImpl_rhoR {α : Type} (oa : OracleComp xSpec α) :
    simulateQ compSpec.romImpl (simulateQ rhoR oa) = simulateQ implR oa :=
  (QueryImpl.simulateQ_compose _ _ _).symm

/-- A run that starts by sampling samples first and leaves the table unchanged. -/
theorem run'_liftM_bind {α β : Type} (p : ProbComp β) (f : β → OracleComp Compression.gameSpec α)
    (c : compSpec.QueryCache) :
    (simulateQ compSpec.romImpl (liftM p >>= f)).run' c =
      p >>= fun x => (simulateQ compSpec.romImpl (f x)).run' c := by
  simp [simulateQ_bind, StateT.run'_eq, StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run]

section C

/-- **The compression experiment as a run of `implR`.** The advantage in the compression
experiment is the probability that `xExp` wins under `implR`, from the table with the presampled
chaining values of BLAKE2s for the first blocks of `firstBlocks S`. -/
theorem advantage_eq_implR (mode : Mode) (A : Compression.Adversary) :
    Compression.advantage mode A = Pr{let win ← (do
      let K ← $ᵗ Vector UInt8 40
      let S ← $ᵗ Node
      let vals ← sampleList (Vector UInt32 8) (firstBlocks S).length
      (simulateQ implR (xExp mode A K S)).run' (viewR (coreOf S vals).pre ∅) :
        ProbComp Bool)}[win = true] := by
  unfold Compression.advantage
  rw [experiment_eq_rhoR]
  refine EvalDistEq.prEvent_eq ?_ _
  rw [run'_liftM_bind]
  refine EvalDistEq.bind_right _ fun K => ?_
  rw [run'_liftM_bind]
  refine EvalDistEq.bind_right _ fun S => ?_
  have hS : (firstBlocks S).Nodup := by
    rw [firstBlocks_eq]
    exact List.nodup_dedup _
  simpa only [coreOf, simulateQ_romImpl_rhoR] using
    (presample_firstBlocks_evalDistEq (simulateQ rhoR (xExp mode A K S)) _ hS).symm

end C

end ROM.B6C
