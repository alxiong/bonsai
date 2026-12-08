import ROM.Instrumented
import Bonsai.Extraction
import Bonsai.Enc
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The pilot: H collisions at honest points

One class of event of the game sequence, bounded in the random-oracle model with the instrumented
experiment and the generic collision lemma: hop G3 → G3.1, "an H query returning an honest node".

Plan: `fv/plans/milestones.md` (item 2, the pilot); `fv/plans/proof-direct.md` (the game sequence
and the organization of the direct finish); `fv/plans/lemmas.md` (R5).

- `hTweak` is the tweak of the role H on oracle points: the public seed and the address of the H
  call that evaluates the point (`Bonsai.Enc.decode`). `nodeTag` is the 20-byte node read from an
  answer.
- `HCollision S s` is the event on the final state `s` of the instrumented experiment: an H call
  under the public seed `S` whose point was sampled by an honest owner, and another H call under
  `S` at the same address, are cached with the same answer.
- `prEvent_honestUnique_and_hCollision_le`: for an adversary of cost at most `q`, the event
  "the honestly sampled H points are unique per seed and address, and there is an H collision at
  an honest point" has probability at most `q / 2^160`, for all honest phases `pre` and `post`.
  `prEvent_hCollision_le` takes uniqueness on every run as a hypothesis (R5 for the role H, an
  abstract description of the honest H calls) and bounds `HCollision` alone.
- `hCollision_of_collision` and `hCollision_of_collision_of_pre` connect the event to
  `Bonsai.Collision`, the collision event of the extraction theorem `Bonsai.extraction_keyGen`,
  under a table that agrees with the final cache.
- `structureAt` and `structureOn` are the honest structure on the paths of given positions as a
  computation in any monad, built from `forsSign`, `signedNode` and `xmssSign`, with their
  naturality. They are candidates for the phases `pre` and `post`.

Not proven here, and needed to remove the hypotheses of the connection: that the forged H call of
`XmssEvent.treeCollision` and `ForsEvent.treeCollision` is evaluated by `verify` (its point is
then cached, `ROM.verifyTrace_mem_cache`); that `structureAt` evaluates the honest H calls of
these events; and R5 for the role H.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games

/-- The 20-byte node that the specification reads from an answer: the answer itself for BLAKE2s,
and `first20` of the 64-byte answer for BLAKE2b. -/
def nodeTag : (point : Point) → point.Out → Node
  | .blake2s _, out => out
  | .blake2b _, out => first20 out
  | .blake2bKey40 _ _, out => first20 out
  | .blake2bKey20 _ _, out => first20 out

/-- The tweak of a point in the role H: the public seed and the address of the H call that
evaluates the point. Other points have no tweak. -/
def hTweak : Point → Option (Node × Address)
  | .blake2s input =>
    match Bonsai.Enc.decode Bonsai.Enc.zeroNode (.blake2s input) with
    | some (.H S A _ _) => some (S, A)
    | _ => none
  | _ => none

/-- The tweak of an H call is its public seed and its address. -/
theorem hTweak_point (S : Node) (A : Address) (L R : Node) :
    hTweak (Call.H S A L R).point = some (S, A) := by
  change (match Bonsai.Enc.decode Bonsai.Enc.zeroNode (Call.H S A L R).point with
    | some (.H S A _ _) => some (S, A)
    | _ => none) = _
  rw [Bonsai.Enc.decode_H]

/-- At a point with an H tweak, the node of a fresh answer takes each value with probability at
most `2^-160`: the answer is 20 uniform bytes. -/
theorem prEvent_nodeTag_le (point : Point) (h : (hTweak point).isSome = true) (v : Node) :
    Pr{let u ← ($ᵗ hashSpec.Range point : ProbComp (hashSpec.Range point))}[nodeTag point u = v] ≤
      1 / 2 ^ 160 := by
  rcases point with input | input | ⟨key, input⟩ | ⟨key, input⟩
  · change Pr{let u ← ($ᵗ Node : ProbComp Node)}[u = v] ≤ 1 / 2 ^ 160
    rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_arrayVector]
    have h8 : Nat.card UInt8 = 2 ^ 8 := by
      rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
    rw [h8, ← pow_mul, one_div]
    norm_num
  all_goals simp [hTweak] at h

/-! ## The event -/

/-- **An H collision at an honest point** (hop G3 → G3.1). In the final state `s` of a run for a
key with public seed `S`: an H call under `S` whose point was sampled by an honest owner, and an H
call under `S` at the same address with other children, are both cached with the same answer. -/
def HCollision (S : Node) (s : OwnedCache Owner hashSpec) : Prop :=
  ∃ (A : Address) (L R L' R' : Node) (o : Owner) (u : Node),
    (L', R') ≠ (L, R) ∧ (o, (Call.H S A L R).point) ∈ s.log ∧ o.honest = true ∧
      s.cache (Call.H S A L R).point = some u ∧ s.cache (Call.H S A L' R').point = some u

/-- An H collision at an honest point is a collision at an honest point for the tweak `hTweak`
and the tag `nodeTag`. -/
theorem honestCollision_of_hCollision {S : Node} {s : OwnedCache Owner hashSpec}
    (h : HCollision S s) : HonestCollision Owner.honest hTweak nodeTag s := by
  obtain ⟨A, L, R, L', R', o, u, hne, hlog, ho, hc, hc'⟩ := h
  refine ⟨o, _, (Call.H S A L' R').point, hlog, ho, fun hp => hne ?_, ?_, ?_, u, u, hc, hc', rfl⟩
  · have := Bonsai.Enc.point_injOn_ofSeed S
      (show Bonsai.Enc.OfSeed S (Call.H S A L' R') from rfl)
      (show Bonsai.Enc.OfSeed S (Call.H S A L R) from rfl) hp
    simpa using this
  · rw [hTweak_point]
    rfl
  · rw [hTweak_point, hTweak_point]

/-- **From the deterministic event to the event of the run.** Let `f` be a table that agrees with
the cache of the state `s`, whose logged points are cached. A collision of the extraction theorem
(`Bonsai.Collision`) between two H calls under the hash functions of `f`, whose honest call was
sampled by an honest owner and whose forged call is cached, is an H collision at an honest point
of `s`. -/
theorem hCollision_of_collision {s : OwnedCache Owner hashSpec} (hs : s.Logged)
    {f : QueryImpl hashSpec Id} (hf : s.cache.AgreesWithFn f) {S : Node} {A : Address}
    {L R L' R' : Node}
    (hc : Bonsai.Collision (Hashes.ofTable f) (.H S A L R) (.H S A L' R')) {o : Owner}
    (ho : o.honest = true) (hlog : (o, (Call.H S A L R).point) ∈ s.log)
    (hcached : (s.cache (Call.H S A L' R').point).isSome = true) : HCollision S s := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hs _ hlog)
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp hcached
  cases hc with
  | H _ _ _ _ _ _ ne eq =>
    have h1 : f (Call.H S A L R).point = u := hf hu
    have h2 : f (Call.H S A L' R').point = u' := hf hu'
    have h3 : f (Call.H S A L' R').point = f (Call.H S A L R).point := eq
    exact ⟨A, L, R, L', R', o, u, ne, hlog, ho, hu,
      hu'.trans (congrArg some ((h2.symm.trans h3).trans h1))⟩

/-! ## The pilot -/

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- **Pilot (hop G3 → G3.1, the H-collision class).** For an adversary of cost at most `q`, in the
instrumented experiment with any honest phases `pre` and `post`: the probability that the points
sampled by honest owners have at most one H call per public seed and address, and that the run
shows an H collision at an honest point under the public seed of the key, is at most
`q / 2^160`. The constant of this class is 1. -/
theorem prEvent_honestUnique_and_hCollision_le (hA : A.QueryBound q qs)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (instrumented mode A pre post)).run OwnedCache.empty}[
        HonestUnique Owner.honest hTweak z.2 ∧ HCollision z.1.S z.2] ≤ q / 2 ^ 160 := by
  have h := prEvent_honestCollision_le (tag := nodeTag) (ε := 1 / 2 ^ 160)
    (fun point hp v => prEvent_nodeTag_le point hp v) _
    (isQueryBoundP_instrumented hA mode pre post)
  rw [mul_one_div] at h
  exact (prEvent_mono_of_support _ _ _ fun z _ hz =>
    ⟨hz.1, honestCollision_of_hCollision hz.2⟩).trans h

/-- **Pilot, against an abstract description of the honest H calls.** Suppose that at the end of
every run the points sampled by honest owners have at most one H call per public seed and address
(R5 for the role H). Then for an adversary of cost at most `q` the probability of an H collision
at an honest point is at most `q / 2^160`. -/
theorem prEvent_hCollision_le (hA : A.QueryBound q qs)
    (pre : SecretKey → OracleComp gameSpec Unit) (post : Transcript → OracleComp gameSpec Unit)
    (huniq : ∀ z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A pre post)).run OwnedCache.empty), HonestUnique Owner.honest hTweak z.2) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (instrumented mode A pre post)).run OwnedCache.empty}[HCollision z.1.S z.2] ≤
      q / 2 ^ 160 :=
  (prEvent_mono_of_support _ _ _ fun z hz h => ⟨huniq z hz, h⟩).trans
    (prEvent_honestUnique_and_hCollision_le hA pre post)

/-! ## Connecting the event of the run to the extraction theorem -/

/-- An H call that the hash functions read from a cache evaluate is an entry of the cache. -/
theorem cache_of_ofCache_H {c : hashSpec.QueryCache} {S : Node} {A : Address} {L R v : Node}
    (h : (Hashes.ofCache c).H S A L R = some v) : c (Call.H S A L R).point = some v :=
  h

/-- **The H-collision event of the extraction theorem is the event of the pilot**, when the
honest structure is computed before the adversary runs. Let the phase `pre` be a
specification-style computation `g sk` that evaluates the honest call of the collision, in the
sense that every cache that settles `g sk` holds its point. For a run of the instrumented
experiment and a table `f` that agrees with the final cache, a collision of `Bonsai.Collision`
between two H calls whose forged call is cached is an H collision at an honest point of the final
state. -/
theorem hCollision_of_collision_of_pre
    {g : SecretKey → (m : Type → Type) → [Monad m] → Hashes m → m Unit}
    (hg : ∀ sk, Natural (g sk)) {post : Transcript → OracleComp gameSpec Unit}
    {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumented mode A (fun sk => g sk (OracleComp gameSpec) Hashes.oracle) post)).run
        OwnedCache.empty))
    {f : QueryImpl hashSpec Id} (hf : z.2.cache.AgreesWithFn f) {S : Node} {A' : Address}
    {L R L' R' : Node}
    (hc : Bonsai.Collision (Hashes.ofTable f) (.H S A' L R) (.H S A' L' R'))
    (hhonest : ∀ c : hashSpec.QueryCache, g z.1.sk Option (Hashes.ofCache c) = some () →
      (c (Call.H S A' L R).point).isSome = true)
    (hforged : (z.2.cache (Call.H S A' L' R').point).isSome = true) : HCollision S z.2 := by
  obtain ⟨c, -, hgc, hown⟩ := exists_cache_of_natural_pre hg hz
  obtain ⟨o, ho, hlog⟩ := hown _ (hhonest c hgc)
  exact hCollision_of_collision (logged_of_mem_support_run _ logged_empty hz) hf hc ho hlog hforged

/-! ## The honest structure as a computation -/

section Structure

variable {m : Type → Type} [Monad m]

/-- The honest structure on the path of the position `J`, computed with the functions that
signing uses: the FORS instance at `J` and, at each of the three layers, the node that the
one-time key on the path signs, its one-time signature and its tree. The results are dropped; the
computation serves for its hash evaluations. -/
def structureAt (H : Hashes m) (k : Seeds) (J : UInt32) : m Unit := do
  let p0 := position 0 J
  let _ ← forsSign H k p0 (Vector.replicate 18 0)
  let V0 ← signedNode H k p0
  let _ ← xmssSign H k p0 V0
  let p1 := position 1 p0.tree
  let V1 ← signedNode H k p1
  let _ ← xmssSign H k p1 V1
  let p2 := position 2 p1.tree
  let V2 ← signedNode H k p2
  let _ ← xmssSign H k p2 V2

/-- The honest structure on the paths of a list of positions. -/
def structureOn (H : Hashes m) (k : Seeds) (positions : List UInt32) : m Unit :=
  positions.forM (structureAt H k)

variable {n : Type → Type} [Monad n] [LawfulMonad m] [LawfulMonad n] (F : m →ᵐ n) (H : Hashes m)

@[simp] theorem map_structureAt (k : Seeds) (J : UInt32) :
    F (structureAt H k J) = structureAt (H.map F) k J := by
  natural [structureAt]

@[simp] theorem map_structureOn (k : Seeds) (positions : List UInt32) :
    F (structureOn H k positions) = structureOn (H.map F) k positions := by
  simp [structureOn]

end Structure

/-- `structureAt` is natural in the monad. -/
theorem natural_structureAt (k : Seeds) (J : UInt32) : Natural fun _ _ H => structureAt H k J :=
  ⟨fun F H => map_structureAt F H k J⟩

/-- `structureOn` is natural in the monad. -/
theorem natural_structureOn (k : Seeds) (positions : List UInt32) :
    Natural fun _ _ H => structureOn H k positions :=
  ⟨fun F H => map_structureOn F H k positions⟩

end ROM
