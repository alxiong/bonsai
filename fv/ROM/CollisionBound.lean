import ROM.Collisions
import Bonsai.Classify
import Bonsai.EventSplit
import Bonsai.ForgedTrace
import Bonsai.HonestTrace
import Bonsai.SpecLemmas
import Roadmap.Attr

/-!
# The collision classes of F, H and T

In either key mode, the probability that the adversary's output shows a collision of F, H or T
against the honest structure is at most `q / 2^160`, with no hypothesis left. The six collision
events of the extraction theorem for these roles share the one bound.

Plan: `fv/plans/proof-direct.md` (direct finish; organization in Lean); `fv/plans/lemmas.md`
(R5).

- `honestStructure sk` is the honest structure on the path of every one of the `2^32` positions
  (`Bonsai.structureOn` over `allPositions`), the phase before the adversary in both key modes.
- `honestUnique_instrumented` is R5 on the run, in both key modes: the honestly sampled points
  have one call of F, H or T per role and address. It combines `ROM.honest_point_mem_trace` with
  the classification of `Bonsai/Classify.lean`.
- `CollisionWin z`: under some table that agrees with the final cache, the adversary's signature
  verifies and shows `Bonsai.CollisionEvent`.
- `fhtCollision_of_collisionWin`: the forged call is cached because the verification evaluates
  it (`Bonsai.forged_evaluated`), and the honest call has an honest owner because the honest
  structure evaluates it (`Bonsai.path_evaluated`).
- `prEvent_collisionWin_le` is the bound.

Regular mode: `structureAt` builds what the signer builds, the leaves of the built slice of each
tree and the leftmost nodes above it. The collision events of the extraction theorem name only
such calls: `Bonsai.PathCall` carries the conditions `slice` and `live`, which the extraction
proves (`Bonsai.L3P.pruned_fold_cases`). A forged path through a leaf outside the built slice
collides at a leftmost node above the slice or shows the residual event `siblingPreimage`.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

/-! ## The honest structure of all positions -/

/-- All `2^32` positions. -/
def allPositions : List UInt32 := (List.range UInt32.size).map UInt32.ofNat

/-- Every position is in `allPositions`. -/
theorem mem_allPositions (J : UInt32) : J ∈ allPositions :=
  List.mem_map.mpr ⟨J.toNat, List.mem_range.mpr J.toNat_lt, by simp⟩

/-- **The honest structure of a key**: the honest structure on the path of every position, as a
computation in any monad. It is the phase before the adversary of the direct finish. -/
def honestStructure (sk : SecretKey) (m : Type → Type) [Monad m] (H : Hashes m) : m Unit :=
  structureOn H sk.toSeeds allPositions

/-- The honest structure is natural in the monad. -/
theorem natural_honestStructure (sk : SecretKey) : Natural (honestStructure sk) :=
  natural_structureOn sk.toSeeds allPositions

/-! ## R5 on the run -/

section R5

variable {mode : Mode} {A : Adversary}

/-- Calls of F, H or T with one tweak have one role and one address. -/
theorem role_address_of_tweak_eq {c c' : Call} (h : Enc.tweak c = Enc.tweak c')
    (hs : (Enc.tweak c).isSome = true) :
    Enc.role c = Enc.role c' ∧ Enc.address c = Enc.address c' := by
  unfold Enc.tweak at h hs
  cases ha : Enc.address c with
  | none => simp [ha] at hs
  | some a =>
    cases ha' : Enc.address c' with
    | none => simp [ha, ha'] at h
    | some a' =>
      simp only [ha, ha', Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1, by rw [h.2]⟩

/-- **R5 for the roles F, H and T.** In the instrumented experiment whose phase before the
adversary is the honest structure of all positions, at the end of every run the points sampled by
honest owners have at most one call of F, H or T per role and address under the public seed of
the key. It holds in both key modes. -/
@[roadmap "R5"]
theorem honestUnique_instrumented {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A (fun sk => honestStructure sk (OracleComp gameSpec) Hashes.oracle)
        fun _ => pure ())).run OwnedCache.empty)) :
    HonestUnique Owner.honest (callTweak z.1.S) z.2 := by
  have : ∀ t : Point, Nonempty (hashSpec.Range t) := fun t => by
    cases t <;> exact ⟨Vector.replicate _ 0⟩
  obtain ⟨f, hf⟩ := QueryCache.exists_agreesWithFn z.2.cache
  have hk : (keyGen (Hashes.ofTable f) z.1.K z.1.S mode).run = z.1.sk :=
    (natural_keyGen _ _ _).ofTable_of_ofCache
      (transcriptWith_reads_cache (mem_support_run_transcriptWith hz)).1 hf
  have hS : z.1.sk.S = z.1.S := by rw [← hk]; rfl
  -- every honestly sampled point is a classified evaluation
  have hclass : ∀ o point, (o, point) ∈ z.2.log → o.honest = true →
      ∃ q, q.point = point ∧ Classified (Hashes.ofTable f) z.1.sk.toSeeds q := by
    intro o point hmem ho
    rcases honest_point_mem_trace natural_honestStructure hz hf hmem ho with
      ⟨q, hq, hp⟩ | ⟨q, hq, hp⟩ | ⟨M, q, hq, hp⟩
    · exact ⟨q, hp, hk ▸ classified_keyGen _ _ _ _ q hq⟩
    · exact ⟨q, hp, classified_structureOn _ _ _ q hq⟩
    · exact ⟨q, hp, classified_sign _ _ _ q hq⟩
  intro e he e' he' ho ho' hsome htw
  obtain ⟨q, hq, c, hqc, hSc, hcall⟩ := hclass e.1 e.2 he ho
  obtain ⟨q', hq', c', hqc', hSc', hcall'⟩ := hclass e'.1 e'.2 he' ho'
  rw [hS] at hSc hSc'
  rw [← hq, hqc] at hsome htw ⊢
  rw [← hq', hqc'] at htw ⊢
  have ht : IsTweaked c := by
    by_contra h
    rw [callTweak_of_not_isTweaked hSc h] at hsome
    cases hsome
  have ht' : IsTweaked c' := by
    by_contra h
    rw [callTweak_of_not_isTweaked hSc' h] at htw
    rw [htw] at hsome
    cases hsome
  rw [(callTweak_of_isTweaked hSc ht).1, (callTweak_of_isTweaked hSc' ht').1] at htw
  obtain ⟨hr, ha⟩ := role_address_of_tweak_eq htw (callTweak_of_isTweaked hSc ht).2
  rw [(hcall ht).eq_of_tweak_eq (hcall' ht') hr ha]

end R5

/-! ## The collision bound -/

section Final

variable {A : Adversary} {q qs : ℕ}

/-- If an iteration in `Option` succeeds, every step succeeds. -/
theorem forM_option_mem {α : Type} {f : α → Option Unit} {l : List α}
    (h : l.forM f = some ()) {a : α} (ha : a ∈ l) : f a = some () := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    change (f b >>= fun _ => l.forM f) = some () at h
    cases hb : f b with
    | none => simp [hb] at h
    | some u =>
      rw [hb] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hb
      · exact ih h ha

/-- **The adversary's output shows a collision of F, H or T.** For some table `f` that agrees
with the final cache: the adversary's signature decodes to `σ`, `verifySignature` accepts it under
the public key of the transcript with the hash functions of `f`, and `σ` shows a collision of F, H
or T against the honest structure of the key (`Bonsai.CollisionEvent`), at the position and FORS
indices of its digest. This is the case of `Bonsai.extraction_keyGen` in which the event is one of
`XmssEvent.treeCollision`, `XmssEvent.otsKeyCollision`, `XmssEvent.chainCollision`,
`ForsEvent.rootsCollision`, `ForsEvent.treeCollision` and `ForsEvent.leafCollision`. -/
def CollisionWin (z : Transcript × OwnedCache Owner hashSpec) : Prop :=
  ∃ (f : QueryImpl hashSpec Id) (σ : Signature), z.2.cache.AgreesWithFn f ∧
    Signature.decode z.1.sig = some σ ∧
    (verifySignature (Hashes.ofTable f) z.1.sk.publicKey z.1.M σ).run = true ∧
    CollisionEvent (Hashes.ofTable f) z.1.sk.toSeeds
      (positionJ (messageDigest (Hashes.ofTable f) σ.R z.1.sk.publicKey z.1.M).run)
      (forsIndices (messageDigest (Hashes.ofTable f) σ.R z.1.sk.publicKey z.1.M).run) σ

/-- In the experiment with the honest structure computed before the adversary, in either key
mode, a collision of F, H or T in the adversary's output is a collision at an honest point of the
final state: the forged call is evaluated by the verification, and the honest call is evaluated
by the honest structure and so sampled by an honest owner. -/
theorem fhtCollision_of_collisionWin {mode : Mode} {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A (fun sk => honestStructure sk (OracleComp gameSpec) Hashes.oracle)
        fun _ => pure ())).run OwnedCache.empty))
    (h : CollisionWin z) : FHTCollision z.1.S z.2 := by
  obtain ⟨f, σ, hf, hσ, hver, honest, forged, hcoll, hpath, hforged⟩ := h
  have hreads := transcriptWith_reads_cache (mem_support_run_transcriptWith hz)
  have hk : (keyGen (Hashes.ofTable f) z.1.K z.1.S mode).run = z.1.sk :=
    (natural_keyGen _ _ _).ofTable_of_ofCache hreads.1 hf
  have hS : z.1.sk.S = z.1.S := by rw [← hk]; rfl
  -- the honest call is evaluated by the honest structure
  obtain ⟨c, hle, hgc, hown⟩ := exists_cache_of_natural_pre natural_honestStructure hz
  have hJ := forM_option_mem hgc (mem_allPositions
    (positionJ (messageDigest (Hashes.ofTable f) σ.R z.1.sk.publicKey z.1.M).run))
  have htr := ((natural_structureAt _ _).trace_of_ofCache hJ
    (agreesWithFn_of_le hle hf)).2
  obtain ⟨qh, hqh, hqp⟩ := path_evaluated (Hashes.ofTable f) _ _ hpath
  have hhon : (c honest.point).isSome = true := by
    rw [← hqp, htr qh (mem_trace.mp hqh)]
    rfl
  obtain ⟨o, ho, hlog⟩ := hown _ hhon
  -- the forged call is evaluated by the verification
  have htv := (verifyTrace_of_ofCache hreads.2.2 hf).2
  obtain ⟨qf, hqf, hqfp⟩ := forged_evaluated (Hashes.ofTable f) z.1.sk.publicKey z.1.M σ hver
    hforged
  rw [← trace_verify (Hashes.ofTable f) z.1.pk z.1.M z.1.sig _ σ
    (Bonsai.SpecLemmas.PublicKey.decode_encode _) hσ] at hqf
  have hcached : (z.2.cache forged.point).isSome = true := by
    rw [← hqfp, htv qf hqf]
    rfl
  exact hS ▸ fhtCollision_of_collision (logged_of_mem_support_run _ logged_empty hz) hf hcoll
    hpath.isTweaked hpath.ofSeed ho hlog hcached

/-- **The collision classes of F, H and T**, in either key mode. For an adversary of cost at
most `q`, in the instrumented experiment with the honest structure of all positions computed
before the adversary: the probability that the adversary's output shows a collision of F, H or T
against the honest structure is at most `q / 2^160`. The six collision events of the extraction
theorem for these roles share this one bound. -/
@[roadmap "DIRECT-COLL"]
theorem prEvent_collisionWin_le {mode : Mode} (hA : A.QueryBound q qs) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (instrumented mode A
          (fun sk => honestStructure sk (OracleComp gameSpec) Hashes.oracle)
          fun _ => pure ())).run OwnedCache.empty}[CollisionWin z] ≤ q / 2 ^ 160 :=
  prEvent_le_of_fhtCollision hA _ _ _ fun _ hz h =>
    ⟨honestUnique_instrumented hz, fhtCollision_of_collisionWin hz h⟩

end Final

end ROM
