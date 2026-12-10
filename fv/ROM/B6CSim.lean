import ROM.B6CTransfer
import ROM.B6CRoles
import ROM.Bridge
import VCVio.OracleComp.QueryTracking.SubSpec

/-!
# B6-C: the simulator

The simulator of `fv/plans/stretch-b6.md` as a handler, and the adversary of the idealized model
that runs a compression adversary against it. It answers compression queries with the hash
oracles of `Surface/Oracle.lean` and randomness of its own.

Plan: `fv/plans/stretch-b6.md` (the simulator, the transfer).

- `wordsOf`, `digest_wordsOf`: the chaining value whose digest is given bytes. A composed hash
  takes every value of its range (`first20s_wordsOf`, `digest_wordsOf`).
- `decodeFinal`: the message that a final compression completes after a known chain of blocks,
  if any. A candidate is accepted only if its blocks and its counter are those of the query.
- `SimState`: the presampled chaining values of BLAKE2s (`pre`: the seed block of S and the
  first blocks of G), the known chains of BLAKE2b (`chains`), and the simulator's own answers
  (`own`).
- `stepS`, `stepB`: one BLAKE2s or BLAKE2b compression. A final compression after a known chain
  is rerouted to the hash oracle at the message it completes; the 20-byte answer of BLAKE2s is
  completed with 12 bytes of the simulator's own answer. A nonfinal BLAKE2b compression that
  extends a known chain makes its fresh answer a known chain. Every other query gets the
  simulator's own lazily sampled answer.
- `simImpl`, `simAdversary`: the handler of the adversary's oracles, and the adversary of the
  idealized model that samples the chaining values of BLAKE2s for the seed of its public key and
  runs the compression adversary against `simImpl`.
- `simAdversary_queryBound`: **the cost relation**. The adversary of the idealized model has the
  cost and the signing queries of the compression adversary: each compression query makes at
  most one hash query, and the verification of the idealized model makes one hash query for each
  hash, where the composed verification makes at least one compression.
- `Simulates`: the compression advantage is at most the advantage of the simulated adversary
  plus `lossC`. It is the statement that remains for B6-C.
- `simulation_of_simulates`, `custodyBoundC_of_simulates`, `regularBoundC_of_simulates`: with
  the cost relation, `Simulates` gives the simulation statement of `ROM/B6CTransfer.lean` and
  the two release statements of the compression model.
- `prEvent_firstBlocks_collision_le`: the presampled values of BLAKE2s are not distinct with
  probability at most `C(N_S + 1, 2) / 2^256`, the first term of `lossC`.
- `Test`: `decodeFinal` reads back the key and message of the inputs of F, H, G, T and keyed
  BLAKE2b from their blocks (`#guard`).
-/

open OracleSpec OracleComp ENNReal

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression

open Surface.Blake2.Word (w ofNat toUInt8 wordLE)

/-! ## Words from bytes -/

section Words

variable {W : Type} [Word W]

/-- The eight words of the little-endian bytes `bytes` (section 2.4). -/
def wordsOf (W : Type) [Word W] (bytes : Array UInt8) : Vector W 8 :=
  Vector.ofFn fun i : Fin 8 => wordLE bytes (i.val * wb W)

/-- The bytes of a block: the little-endian encoding of its sixteen words. -/
def blockBytes (b : Vector W 16) : Array UInt8 :=
  (Array.range (bb W)).map fun j =>
    toUInt8 (b.toArray.getD (j / wb W) (ofNat 0) >>> ofNat (8 * (j % wb W)))

/-- The digest of the words of `nn` bytes is those bytes. -/
theorem digest_wordsOf [LEWord W] {nn : ℕ} (hnn : nn ≤ 8 * wb W) (b : Vector UInt8 nn) :
    digest nn (wordsOf W b.toArray) = b := by
  have hpos := LEWord.pos (W := W)
  refine Vector.ext fun j hj => ?_
  have hq : j / wb W < 8 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hget : (wordsOf W b.toArray).toArray.getD (j / wb W) (ofNat 0) =
      wordLE b.toArray (j / wb W * wb W) := by
    simp [wordsOf, Array.getD, hq]
  simp only [digest, Vector.getElem_map, Vector.getElem_range, hget]
  rw [LEWord.byte _ _ _ (Nat.mod_lt _ hpos), Nat.div_add_mod']
  simp [Array.getD, hj]

/-- A BLAKE2s state whose first 20 digest bytes are `u`. -/
def stateOfNode (u : Node) : Vector UInt32 8 := wordsOf UInt32 (u.toArray ++ zeros 12)

/-- The first 20 digest bytes of `stateOfNode u` are `u`. -/
theorem first20s_stateOfNode (u : Node) : first20s (stateOfNode u) = u := by
  have h := digest_wordsOf (W := UInt32) (nn := 32) (by decide)
    ⟨u.toArray ++ zeros 12, by simp [zeros]⟩
  refine Vector.ext fun i hi => ?_
  have := congrArg (fun v : Vector UInt8 32 => v[i]'(by omega)) h
  simp only at this
  simp only [first20s, Vector.getElem_ofFn, stateOfNode, Fin.getElem_fin]
  rw [this]
  simp [Array.getElem_append_left (show i < u.toArray.size by simpa using hi)]

end Words

/-! ## The simulator -/

/-- The oracles of a compression adversary: uniform sampling, the compression oracles and the
signing oracle. -/
abbrev advSpecC := Compression.gameSpec + Games.signSpec

/-- The oracles of an adversary of the idealized model: uniform sampling, the hash oracles and the
signing oracle. -/
abbrev advSpecH := Games.gameSpec + Games.signSpec

/-- A query to the hash oracles by an adversary of the idealized model. -/
def hashQ (p : Point) : OracleComp advSpecH p.Out :=
  liftM (advSpecH.query (.inl (.inr p)))

section Decode

variable {W : Type} [Word W] [DecidableEq W]

/-- The message, with its key, that a final compression with block `m` and counter `t` completes
after the chain of blocks `P` from the initial state of key length `kk`, if any. The candidates
are the messages of the bytes of `P` and `m` that end in the block `m`; a candidate is accepted
if its blocks are `P` followed by `m` and its final counter is `t` (RFC 7693 section 3.3). -/
def decodeFinal (kk : ℕ) (P : List (Vector W 16)) (m : Vector W 16) (t : Fin (2 ^ (2 * w W))) :
    Option (Array UInt8 × Array UInt8) :=
  let d := P ++ [m]
  let B := (d.map blockBytes).foldl (· ++ ·) #[]
  let key := B.extract 0 kk
  let start := if kk = 0 then 0 else bb W
  let base := bb W * (d.length - (if kk = 0 then 0 else 1) - 1)
  (List.range (bb W + 1)).findSome? fun r =>
    let msg := B.extract start (start + base + r)
    if blocks key msg = d ∧ counter (W := W) (if kk = 0 then msg.size else msg.size + bb W) = t
    then some (key, msg) else none

end Decode

/-- The point of BLAKE2b-512 with key `key`: unkeyed, or keyed with 40 or 20 bytes. -/
def pointB (key msg : Array UInt8) : Option Point :=
  if key.size = 0 then some (.blake2b msg)
  else if h : key.size = 40 then some (.blake2bKey40 ⟨key, h⟩ msg)
  else if h : key.size = 20 then some (.blake2bKey20 ⟨key, h⟩ msg)
  else none

/-- The bytes of an answer of the hash oracles. -/
def outBytes : (p : Point) → p.Out → Array UInt8
  | .blake2s _, r => r.toArray
  | .blake2b _, r => r.toArray
  | .blake2bKey40 _ _, r => r.toArray
  | .blake2bKey20 _ _, r => r.toArray

/-- A BLAKE2s answer whose first 20 digest bytes are `r` and whose last 12 are those of `v`. -/
def completeS (r : Node) (v : Vector UInt32 8) : Vector UInt32 8 :=
  wordsOf UInt32 (r.toArray ++ (digest 32 v).toArray.extract 20 32)

/-- The state of the simulator. -/
structure SimState where
  /-- The presampled chaining values of BLAKE2s: a first block over the initial state of
  BLAKE2s-256, with counter 64 and not final, and its chaining value. -/
  pre : List (Vector UInt32 16 × Vector UInt32 8)
  /-- The known chains of BLAKE2b-512: a chaining value, the key length of its initial state, and
  the blocks from the initial state to it. -/
  chains : Vector UInt64 8 → Option (ℕ × List (Vector UInt64 16))
  /-- The simulator's own answers. -/
  own : compSpec.QueryCache

/-- The known chains at the start: the three initial states of BLAKE2b-512 in the specification,
for key lengths 0, 20 and 40. -/
def chains₀ (h : Vector UInt64 8) : Option (ℕ × List (Vector UInt64 16)) :=
  if h = initState 0 64 then some (0, [])
  else if h = initState 20 64 then some (20, [])
  else if h = initState 40 64 then some (40, [])
  else none

/-- The simulator's own answer at a query: the stored one, or a fresh uniform one, stored. -/
def ownAnswer (x : Compression.Query) : StateT SimState (OracleComp advSpecH) x.Out := do
  let s ← get
  match s.own x with
  | some y => pure y
  | none =>
    let y ← (liftM ($ᵗ x.Out : ProbComp x.Out) : OracleComp advSpecH x.Out)
    set { s with own := s.own.cacheQuery x y }
    pure y

/-- A query to the BLAKE2s oracle. -/
def hashS (msg : Bytes) : OracleComp advSpecH Node := hashQ (.blake2s msg)

/-- The simulator's own answer at a BLAKE2s compression. -/
def ownS (x : Input UInt32) : StateT SimState (OracleComp advSpecH) (Vector UInt32 8) :=
  ownAnswer (.blake2s x)

/-- The simulator's own answer at a BLAKE2b compression. -/
def ownB (x : Input UInt64) : StateT SimState (OracleComp advSpecH) (Vector UInt64 8) :=
  ownAnswer (.blake2b x)

/-- A rerouted BLAKE2b compression: the query to the oracle at the point, read as a chaining
value. -/
def hashB (p : Point) : OracleComp advSpecH (Vector UInt64 8) := do
  let r ← hashQ p
  pure (wordsOf UInt64 (outBytes p r))

/-- The simulator's stored answer at a BLAKE2b compression, if any. -/
def SimState.ownB? (s : SimState) (x : Input UInt64) : Option (Vector UInt64 8) :=
  s.own (.blake2b x)

/-- A fresh uniform chaining value of BLAKE2b. -/
def sampleB : OracleComp advSpecH (Vector UInt64 8) :=
  liftM ($ᵗ Vector UInt64 8 : ProbComp (Vector UInt64 8))

/-- One BLAKE2s compression. A first block with a presampled chaining value gets it. A final
compression at a presampled chaining value that completes a message after its first block is
rerouted to the BLAKE2s oracle at that message, and the answer is completed with the last 12
bytes of the simulator's own answer. Every other query gets the simulator's own answer. -/
def stepS (x : Input UInt32) : StateT SimState (OracleComp advSpecH) (Vector UInt32 8) := do
  let s ← get
  if x.h = initState 0 32 ∧ x.t = counter 64 ∧ x.f = false then
    match s.pre.lookup x.m with
    | some v => pure v
    | none => ownS x
  else if x.f = true then
    match s.pre.find? (fun e => decide (e.2 = x.h)) with
    | some (b, _) =>
      match decodeFinal 0 [b] x.m x.t with
      | some (_, msg) => do
        let r ← (hashS msg : OracleComp advSpecH Node)
        let v ← ownS x
        pure (completeS r v)
      | none => ownS x
    | none => ownS x
  else ownS x

/-- One BLAKE2b compression. A final compression after a known chain that completes a message is
rerouted to the BLAKE2b oracle at that message. A nonfinal compression that extends a known chain
gets the simulator's own answer, and a fresh answer becomes a known chain. Every other query gets
the simulator's own answer. -/
def stepB (x : Input UInt64) : StateT SimState (OracleComp advSpecH) (Vector UInt64 8) := do
  let s ← get
  match s.chains x.h with
  | none => ownB x
  | some (kk, P) =>
    if x.f = true then
      match (decodeFinal kk P x.m x.t).bind fun km => pointB km.1 km.2 with
      | some p => (hashB p : OracleComp advSpecH (Vector UInt64 8))
      | none => ownB x
    else if x.t = counter (bb UInt64 * (P.length + 1)) then
      match s.ownB? x with
      | some y => pure y
      | none => do
        let y ← (sampleB : OracleComp advSpecH (Vector UInt64 8))
        set { s with
          own := s.own.cacheQuery (.blake2b x) y
          chains := if s.chains y = none then Function.update s.chains y (some (kk, P ++ [x.m]))
            else s.chains }
        pure y
    else ownB x

/-- The simulator as a handler of the compression adversary's oracles: uniform sampling and the
signing oracle pass through, compressions are answered by `stepS` and `stepB`. -/
def simImpl : QueryImpl advSpecC (StateT SimState (OracleComp advSpecH)) :=
  ⟨fun t => match t with
    | .inl (.inl n) => liftM (advSpecH.query (.inl (.inl n)))
    | .inl (.inr (.blake2s x)) => stepS x
    | .inl (.inr (.blake2b x)) => stepB x
    | .inr M => liftM (advSpecH.query (.inr M))⟩

/-- The first blocks of BLAKE2s whose chaining values the simulator samples in advance: the seed
block of `S` (F and H) and the first blocks of G (`digitBlocks S`), without repetition. -/
def firstBlocks (S : Node) : List (Vector UInt32 16) :=
  (block (seedInput S) 0 :: digitBlocks S).dedup

/-- The initial state of the simulator for the public seed `S`: independent uniform chaining
values for the first blocks of `firstBlocks S`, and the initial states of BLAKE2b. -/
def initSim (S : Node) : ProbComp SimState := do
  let vals ← sampleList (Vector UInt32 8) (firstBlocks S).length
  pure { pre := (firstBlocks S).zip vals, chains := chains₀, own := ∅ }

/-- The public seed of public-key bytes: the first 20 bytes. -/
def pkSeed (pk : Bytes) : Node := Vector.ofFn fun i : Fin 20 => pk.getD i 0

/-- **The simulated adversary.** The adversary of the idealized model that samples the initial
state of the simulator for the seed of its public key and runs the compression adversary `A`
against the simulator. -/
def simAdversary (A : Compression.Adversary) : Games.Adversary where
  main pk := do
    let st ← (liftM (initSim (pkSeed pk)) : OracleComp advSpecH SimState)
    (simulateQ simImpl (A.main pk)).run' st

end ROM.B6C

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression

/-! ## Query bounds through handlers -/

section Bounds

variable {ι ι' σ : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
  {p : ι → Prop} [DecidablePred p] {p' : ι' → Prop} [DecidablePred p']

/-- A program followed by a continuation, run through a stateful handler whose step on a
`p`-query makes at most one `p'`-query and otherwise none, followed by a continuation `g'` that
has every `p'`-budget that `g` has as a `p`-budget, makes at most as many `p'`-queries as the
program followed by `g` makes `p`-queries. -/
theorem isQueryBoundP_run'_bind {impl : QueryImpl spec (StateT σ (OracleComp spec'))}
    (hstep : ∀ t s, IsQueryBoundP ((impl t).run s) p' (if p t then 1 else 0))
    {α β γ : Type} {g : α → OracleComp spec β} {g' : α → OracleComp spec' γ}
    (hg : ∀ x n, IsQueryBoundP (g x) p n → IsQueryBoundP (g' x) p' n)
    (oa : OracleComp spec α) {n : ℕ} (h : IsQueryBoundP (oa >>= g) p n) (s : σ) :
    IsQueryBoundP ((simulateQ impl oa).run' s >>= g') p' n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure x =>
    rw [pure_bind] at h
    simpa using hg x n h
  | query_bind t k ih =>
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind,
      bind_assoc]
    have hk : ∀ us : spec.Range t × σ, IsQueryBoundP
        ((Prod.fst <$> (simulateQ impl (k us.1)).run us.2) >>= g') p'
          (if p t then n - 1 else n) := fun us => by
      have := ih us.1 (h.2 us.1) us.2
      rwa [StateT.run'_eq] at this
    by_cases hp : p t
    · have hn : 0 < n := h.1.resolve_left (not_not.2 hp)
      have := isQueryBoundP_bind (hstep t s) fun us _ => hk us
      simp only [hp, ite_true] at this
      exact this.mono (by omega)
    · have := isQueryBoundP_bind (hstep t s) fun us _ => hk us
      simpa [hp] using this

/-- A program whose run through a handler makes at most `n` `p'`-queries makes at most `n`
`p`-queries, if each `p`-query of the handler makes at least one `p'`-query before it can answer
every value, and every other query can answer every value without `p'`-queries. -/
theorem isQueryBoundP_of_simulateQ {impl : QueryImpl spec (OracleComp spec')}
    (hstep : ∀ (t : spec.Domain) {β : Type} (k : spec.Range t → OracleComp spec' β) (n : ℕ),
      IsQueryBoundP (impl t >>= k) p' n →
        (p t → 0 < n) ∧ ∀ u, IsQueryBoundP (k u) p' (if p t then n - 1 else n))
    {α : Type} (oa : OracleComp spec α) {n : ℕ} (h : IsQueryBoundP (simulateQ impl oa) p' n) :
    IsQueryBoundP oa p n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x => exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query] at h
    obtain ⟨hn, hk⟩ := hstep t _ n h
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨?_, fun u => ih u (hk u)⟩
    by_cases hp : p t
    · exact Or.inr (hn hp)
    · exact Or.inl hp

end Bounds

end ROM.B6C

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression

/-! ## The steps of the simulator make at most one hash query -/

section Steps

/-- Uniform sampling, lifted to the oracles of the idealized adversary, makes no query outside
uniform sampling. -/
theorem isQueryBoundP_liftM_probComp {p : advSpecH.Domain → Prop} [DecidablePred p]
    (hp : ∀ n, ¬ p (.inl (.inl n))) {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : OracleComp advSpecH α) p 0 := by
  change (liftComp (liftComp oa Games.gameSpec) advSpecH).IsQueryBoundP p 0
  refine IsQueryBoundP.liftComp_subSpec (p := fun t => p (SubSpec.onQuery t)) (fun _ => Iff.rfl) ?_
  exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False)
      (fun t => by simpa [SubSpec.onQuery] using hp t) (isQueryBoundP_false oa 0)

variable {p : advSpecH.Domain → Prop} [DecidablePred p]

/-- The simulator's own answer makes no query outside uniform sampling. -/
theorem isQueryBoundP_ownAnswer (hp : ∀ n, ¬ p (.inl (.inl n))) (x : Compression.Query)
    (s : SimState) : IsQueryBoundP ((ownAnswer x).run s) p 0 := by
  unfold ownAnswer
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · simp
  · simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_probComp hp _) fun _ => isQueryBoundP_pure _ _ _

/-- A BLAKE2s step of the simulator makes at most one hash query. -/
theorem isQueryBoundP_stepS (hp : ∀ n, ¬ p (.inl (.inl n))) {c : ℕ}
    (hq : ∀ pt, IsQueryBoundP (hashQ pt) p c) (x : Input UInt32)
    (s : SimState) : IsQueryBoundP ((stepS x).run s) p c := by
  have ho0 : ∀ y s, IsQueryBoundP ((ownS y).run s) p 0 := fun y s => isQueryBoundP_ownAnswer hp _ s
  have ho : ∀ y s, IsQueryBoundP ((ownS y).run s) p c := fun y s =>
    (ho0 y s).mono (Nat.zero_le _)
  unfold stepS
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · split
    · simp
    · exact ho _ _
  · split
    · split
      · simp only [StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind]
        rw [← Nat.add_zero c]
        exact isQueryBoundP_bind (hq (.blake2s _)) fun r _ =>
          isQueryBoundP_bind_zero_right (ho0 _ _) fun _ => isQueryBoundP_pure _ _ _
      · exact ho _ _
    · exact ho _ _
  · exact ho _ _

/-- A BLAKE2b step of the simulator makes at most one hash query. -/
theorem isQueryBoundP_stepB (hp : ∀ n, ¬ p (.inl (.inl n))) {c : ℕ}
    (hq : ∀ pt, IsQueryBoundP (hashQ pt) p c) (x : Input UInt64)
    (s : SimState) : IsQueryBoundP ((stepB x).run s) p c := by
  have ho : ∀ y s, IsQueryBoundP ((ownB y).run s) p c := fun y s =>
    (isQueryBoundP_ownAnswer hp _ s).mono (Nat.zero_le _)
  unfold stepB
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact ho _ _
  · split_ifs
    · split
      · show IsQueryBoundP (hashB _ >>= fun a => pure (a, s)) p c
        unfold hashB
        rw [bind_assoc]
        rw [← Nat.add_zero c]
        exact isQueryBoundP_bind (hq _) fun _ _ => isQueryBoundP_pure _ _ _
      · exact ho _ _
    · split
      · simp
      · simp only [StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind, StateT.run_set]
        exact (isQueryBoundP_bind (n := 0) (m := c) (isQueryBoundP_liftM_probComp hp _)
          fun _ _ => isQueryBoundP_pure _ _ c).mono (by omega)
    · exact ho _ _
end Steps

end ROM.B6C

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression Bonsai

/-! ## The cost relation -/

section Cost

/-- The hash queries of an idealized adversary. -/
abbrev IsHashQ (t : advSpecH.Domain) : Prop := Games.isHashQuery t = true

/-- The signing queries of an idealized adversary. -/
abbrev IsSignQH (t : advSpecH.Domain) : Prop := Games.isSignQuery t = true

/-- The compression queries of a compression adversary. -/
abbrev IsCompQ (t : advSpecC.Domain) : Prop := Compression.isCompQuery t = true

/-- The signing queries of a compression adversary. -/
abbrev IsSignQC (t : advSpecC.Domain) : Prop := Compression.isSignQuery t = true

/-- A step of the simulator makes at most one hash query, and none for a query other than a
compression. -/
theorem isQueryBoundP_simImpl_hash (t : advSpecC.Domain) (s : SimState) :
    IsQueryBoundP ((simImpl t).run s) IsHashQ (if IsCompQ t then 1 else 0) := by
  have hp : ∀ n, ¬ IsHashQ (.inl (.inl n)) := fun n => by simp [IsHashQ, Games.isHashQuery]
  have hq : ∀ pt, IsQueryBoundP (hashQ pt) IsHashQ 1 := fun pt =>
    (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  rcases t with (n | (x | x)) | M
  · simp only [IsCompQ, Compression.isCompQuery]
    simp only [simImpl, StateT.run_monadLift]
    exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff _ _ _).2 fun h => by
      simp [IsHashQ, Games.isHashQuery] at h) fun _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_stepS hp hq x s
  · exact isQueryBoundP_stepB hp hq x s
  · simp only [IsCompQ, Compression.isCompQuery]
    simp only [simImpl, StateT.run_monadLift]
    exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff _ _ _).2 fun h => by
      simp [IsHashQ, Games.isHashQuery] at h) fun _ => isQueryBoundP_pure _ _ _

/-- A step of the simulator makes one signing query for a signing query, and none otherwise. -/
theorem isQueryBoundP_simImpl_sign (t : advSpecC.Domain) (s : SimState) :
    IsQueryBoundP ((simImpl t).run s) IsSignQH (if IsSignQC t then 1 else 0) := by
  have hp : ∀ n, ¬ IsSignQH (.inl (.inl n)) := fun n => by simp [IsSignQH, Games.isSignQuery]
  have hq : ∀ pt, IsQueryBoundP (hashQ pt) IsSignQH 0 := fun pt =>
    (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [IsSignQH, Games.isSignQuery] at h
  rcases t with (n | (x | x)) | M
  · simp only [IsSignQC, Compression.isSignQuery]
    simp only [simImpl, StateT.run_monadLift]
    exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff _ _ _).2 fun h => by
      simp [IsSignQH, Games.isSignQuery] at h) fun _ => isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_stepS hp hq x s
  · exact isQueryBoundP_stepB hp hq x s
  · simp only [IsSignQC, Compression.isSignQuery]
    simp only [simImpl, StateT.run_monadLift]
    simp

/-- The hash primitives composed from compressions, as a handler of the idealized adversary's
oracles: uniform sampling and the signing oracle pass through. -/
def composeImpl : QueryImpl advSpecH (OracleComp advSpecC) :=
  ⟨fun t => match t with
    | .inl (.inl n) => liftM (advSpecC.query (.inl (.inl n)))
    | .inl (.inr p) => (Hashes.compression : Hashes (OracleComp advSpecC)).query p
    | .inr M => liftM (advSpecC.query (.inr M))⟩

/-- The hash oracles answered by `composeImpl` are the composed primitives. -/
theorem map_oracle_composeImpl :
    (Hashes.oracle : Hashes (OracleComp advSpecH)).map (simulateQ' composeImpl) =
      Hashes.compression := by
  simp only [Hashes.map, Hashes.oracle]
  congr 1 <;> (repeat (refine funext fun _ => ?_)) <;>
    exact simulateQ_spec_query composeImpl (.inl (.inr _))

/-- Verification with the composed primitives is verification against the hash oracles, answered
by `composeImpl`. -/
theorem verify_compression_eq (pk M sig : Bytes) :
    (verify Hashes.compression pk M sig : OracleComp advSpecC Bool) =
      simulateQ composeImpl (verify (Hashes.oracle : Hashes (OracleComp advSpecH)) pk M sig) := by
  rw [← simulateQ'_apply, (natural_verify pk M sig).map_eq, map_oracle_composeImpl]

/-- The blocks of an input are not empty. -/
theorem blocks_ne_nil {W : Type} [Word W] [LEWord W] (key msg : Array UInt8) :
    (blocks key msg : List (Vector W 16)) ≠ [] := by
  have hbb : 0 < bb W := Nat.mul_pos (by norm_num) LEWord.pos
  unfold blocks
  by_cases hk : key.size = 0
  · by_cases hm : msg.size = 0
    · simp [hk, hm]
    · have : 0 < (msg.size + bb W - 1) / bb W := Nat.div_pos (by omega) hbb
      simp only [hk, hm, and_false, ite_false, ite_true, List.nil_append, ne_eq, List.map_eq_nil_iff,
        List.range_eq_nil]
      omega
  · simp [hk]

/-- A chain of compression queries over a nonempty list of blocks, followed by a continuation,
makes a compression query before the continuation, which may then get every chaining value. -/
theorem compressBlocksWith_bound {W : Type} [Word W]
    (C : Input W → OracleComp advSpecC (Vector W 8))
    (hC : ∀ x {γ : Type} (k : Vector W 8 → OracleComp advSpecC γ) n,
      IsQueryBoundP (C x >>= k) IsCompQ n → 0 < n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - 1))
    {γ : Type} (k : Vector W 8 → OracleComp advSpecC γ) :
    ∀ (d : List (Vector W 16)) (h : Vector W 8) (t tl n : ℕ), d ≠ [] →
      IsQueryBoundP (compressBlocksWith C h t tl d >>= k) IsCompQ n →
        0 < n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - 1)
  | [], _, _, _, _, hd, _ => absurd rfl hd
  | [di], h, t, tl, n, _, hb => hC _ k n hb
  | di :: e :: rest, h, t, tl, n, _, hb => by
    simp only [compressBlocksWith, bind_assoc] at hb
    obtain ⟨hn, hk⟩ := hC _ _ n hb
    obtain ⟨hn', hk'⟩ := compressBlocksWith_bound C hC k (e :: rest) _ _ _ _ (List.cons_ne_nil _ _)
      (hk (Vector.replicate 8 (Word.ofNat 0)))
    exact ⟨hn, fun v => (hk' v).mono (by omega)⟩

/-- A compression query makes one compression query, after which the continuation may get every
chaining value. -/
theorem compress_bound_s (x : Input UInt32) {γ : Type} (k : Vector UInt32 8 → OracleComp advSpecC γ)
    (n : ℕ) (h : IsQueryBoundP ((compressS x : OracleComp advSpecC _) >>= k) IsCompQ n) :
    0 < n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - 1) := by
  have h' : IsQueryBoundP (liftM (advSpecC.query (.inl (.inr (.blake2s x)))) >>= k) IsCompQ n := h
  obtain ⟨h1, h2⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h'
  exact ⟨h1.resolve_left (by simp [IsCompQ, Compression.isCompQuery]), fun v => by
    simpa [IsCompQ, Compression.isCompQuery] using h2 v⟩

/-- `compress_bound_s` for BLAKE2b. -/
theorem compress_bound_b (x : Input UInt64) {γ : Type} (k : Vector UInt64 8 → OracleComp advSpecC γ)
    (n : ℕ) (h : IsQueryBoundP ((compressB x : OracleComp advSpecC _) >>= k) IsCompQ n) :
    0 < n ∧ ∀ v, IsQueryBoundP (k v) IsCompQ (n - 1) := by
  have h' : IsQueryBoundP (liftM (advSpecC.query (.inl (.inr (.blake2b x)))) >>= k) IsCompQ n := h
  obtain ⟨h1, h2⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h'
  exact ⟨h1.resolve_left (by simp [IsCompQ, Compression.isCompQuery]), fun v => by
    simpa [IsCompQ, Compression.isCompQuery] using h2 v⟩

/-- A composed BLAKE2s hash makes at least one compression query, after which the continuation
may get every value of the hash. -/
theorem hash_bound_s (input : Bytes) {γ : Type} (k : Node → OracleComp advSpecC γ) (n : ℕ)
    (h : IsQueryBoundP ((Hashes.compression : Hashes (OracleComp advSpecC)).blake2s input >>= k)
      IsCompQ n) :
    0 < n ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (n - 1) := by
  simp only [Hashes.compression, hashWith, BLAKE2With, bind_assoc, pure_bind] at h
  obtain ⟨hn, hk⟩ := compressBlocksWith_bound compressS compress_bound_s _ _ _ _ _ _
    (blocks_ne_nil _ _) h
  refine ⟨hn, fun u => ?_⟩
  have := hk (stateOfNode u)
  change IsQueryBoundP (k (first20s (stateOfNode u))) _ _ at this
  rwa [first20s_stateOfNode] at this

/-- A composed BLAKE2b hash, unkeyed or keyed, makes at least one compression query, after which
the continuation may get every value of the hash. -/
theorem hash_bound_b (key input : Bytes) {γ : Type}
    (k : Vector UInt8 64 → OracleComp advSpecC γ) (n : ℕ)
    (h : IsQueryBoundP ((hashWith compressB 64 key input : OracleComp advSpecC _) >>= k)
      IsCompQ n) :
    0 < n ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (n - 1) := by
  simp only [hashWith, BLAKE2With, bind_assoc, pure_bind] at h
  obtain ⟨hn, hk⟩ := compressBlocksWith_bound compressB compress_bound_b _ _ _ _ _ _
    (blocks_ne_nil _ _) h
  refine ⟨hn, fun u => ?_⟩
  have := hk (wordsOf UInt64 u.toArray)
  rwa [digest_wordsOf (by decide)] at this

/-- A composed hash makes at least one compression query, after which the continuation may get
every value of the hash. -/
theorem hash_bound (p : Point) {γ : Type} (k : p.Out → OracleComp advSpecC γ) (n : ℕ)
    (h : IsQueryBoundP ((Hashes.compression : Hashes (OracleComp advSpecC)).query p >>= k)
      IsCompQ n) :
    0 < n ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (n - 1) := by
  cases p with
  | blake2s input => exact hash_bound_s input k n h
  | blake2b input => exact hash_bound_b _ input k n h
  | blake2bKey40 key input => exact hash_bound_b _ input k n h
  | blake2bKey20 key input => exact hash_bound_b _ input k n h

/-- Each step of `composeImpl`: a hash query makes at least one compression query before its
continuation may get every value; another query makes none. -/
theorem composeImpl_step (t : advSpecH.Domain) {β : Type} (k : advSpecH.Range t → OracleComp advSpecC β)
    (n : ℕ) (h : IsQueryBoundP (composeImpl t >>= k) IsCompQ n) :
    (IsHashQ t → 0 < n) ∧ ∀ u, IsQueryBoundP (k u) IsCompQ (if IsHashQ t then n - 1 else n) := by
  rcases t with (m | p) | M
  · rw [show composeImpl (.inl (.inl m)) = liftM (advSpecC.query (.inl (.inl m))) from rfl,
      isQueryBoundP_query_bind_iff] at h
    simpa [IsHashQ, Games.isHashQuery, IsCompQ, Compression.isCompQuery] using h.2
  · obtain ⟨hn, hk⟩ := hash_bound p k n h
    exact ⟨fun _ => hn, fun u => by simpa [IsHashQ, Games.isHashQuery] using hk u⟩
  · rw [show composeImpl (.inr M) = liftM (advSpecC.query (.inr M)) from rfl,
      isQueryBoundP_query_bind_iff] at h
    simpa [IsHashQ, Games.isHashQuery, IsCompQ, Compression.isCompQuery] using h.2

/-- **The cost relation.** The simulated adversary has the cost and the signing queries of the
compression adversary: at most `q` hash queries, including those that verify its output, and at
most `qs` signing queries. -/
theorem simAdversary_queryBound {A : Compression.Adversary} {q qs : ℕ} (hA : A.QueryBound q qs) :
    (simAdversary A).QueryBound q qs where
  hash pk := by
    have hv : ∀ (x : Bytes × Bytes) (n : ℕ),
        IsQueryBoundP (verify Hashes.compression pk x.1 x.2 : OracleComp advSpecC Bool) IsCompQ n →
          IsQueryBoundP (verify Hashes.oracle pk x.1 x.2 : OracleComp advSpecH Bool) IsHashQ n :=
      fun x n hx => by
        rw [verify_compression_eq] at hx
        exact isQueryBoundP_of_simulateQ (fun t _ k n h => composeImpl_step t k n h) _ hx
    have h := isQueryBoundP_run'_bind isQueryBoundP_simImpl_hash hv (A.main pk) (hA.comp pk)
    unfold Games.Adversary.forgeAndVerify simAdversary
    rw [bind_assoc]
    simpa using isQueryBoundP_bind (n := 0) (m := q)
      (isQueryBoundP_liftM_probComp (fun n => by simp [IsHashQ, Games.isHashQuery]) _)
      fun st _ => h st
  sign pk := by
    have h := isQueryBoundP_run'_bind (g := fun x => (pure x : OracleComp advSpecC _))
      (g' := fun x => (pure x : OracleComp advSpecH _)) isQueryBoundP_simImpl_sign
      (fun x n _ => isQueryBoundP_pure _ _ _) (A.main pk) (by simpa using hA.sign pk)
    unfold simAdversary
    simpa using isQueryBoundP_bind (n := 0) (m := qs)
      (isQueryBoundP_liftM_probComp (fun n => by simp [Games.isSignQuery]) _)
      fun st _ => by simpa using h st

end Cost

/-! ## The remaining statement -/

/-- **The simulation bound.** For every compression adversary `A` of cost `q` with `qs` signing
queries within the budget, the compression advantage of `A` is at most the advantage of the
simulated adversary in the idealized model plus `lossC q qs`. This is the statement that remains
for B6-C (`fv/plans/stretch-b6.md`): the per-role statements in the experiment, the loss of G
(`prEvent_digitCollision_le`) and the BLAKE2b term. -/
def Simulates (mode : Mode) : Prop :=
  ∀ (A : Compression.Adversary) (q qs : ℕ), SignerHyp mode qs → A.QueryBound q qs →
    Compression.advantage mode A ≤ Games.advantage mode (simAdversary A) + lossC q qs

/-- The simulation bound gives the simulation statement of `ROM/B6CTransfer.lean`, with the
simulated adversary and the cost relation. -/
theorem simulation_of_simulates {mode : Mode} (h : Simulates mode) : Simulation mode lossC :=
  fun A q qs hs hA => ⟨simAdversary A, simAdversary_queryBound hA, h A q qs hs hA⟩

/-- **Custody keys in the compression model**, from the simulation bound. -/
theorem custodyBoundC_of_simulates (h : Simulates .custody) :
    Compression.CustodyBoundC (17 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 +
        lossC q qs :=
  custodyBoundC_of_simulation (simulation_of_simulates h)

/-- **Regular keys in the compression model**, from the simulation bound. -/
theorem regularBoundC_of_simulates (h : Simulates .regular) :
    Compression.RegularBoundC (45 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 + lossC q qs :=
  regularBoundC_of_simulation (simulation_of_simulates h)

/-! ## The loss of the presampled values -/

/-- There are at most `N_S + 1` first blocks to presample. -/
theorem length_firstBlocks_le (S : Node) : (firstBlocks S).length ≤ digitBlockCount + 1 := by
  have h := (List.dedup_sublist (block (seedInput S) 0 :: digitBlocks S)).length_le
  rw [List.length_cons, length_digitBlocks] at h
  exact h

/-- **The loss of the presampled values.** The chaining values that the simulated adversary
samples for the first blocks of BLAKE2s (the seed block of `S` and the first blocks of G) are not
distinct with probability at most `C(N_S + 1, 2) / 2^256`, the first term of `lossC`. -/
theorem prEvent_firstBlocks_collision_le (S : Node) :
    Pr{let l ← sampleList (Vector UInt32 8) (firstBlocks S).length}[¬ l.Nodup] ≤
      ((digitBlockCount + 1).choose 2 : ℕ) / 2 ^ 256 := by
  have hc : ((firstBlocks S).length.choose 2 : ℝ≥0∞) ≤ ((digitBlockCount + 1).choose 2 : ℕ) :=
    Nat.cast_le.2 (Nat.choose_le_choose 2 (length_firstBlocks_le S))
  calc _ ≤ ((firstBlocks S).length.choose 2 : ℝ≥0∞) * (1 / 2 ^ 256) :=
        prEvent_not_nodup_sampleList_le (fun a => (prEvent_chain_eq a).le) _
    _ ≤ ((digitBlockCount + 1).choose 2 : ℕ) * (1 / 2 ^ 256) := by gcongr
    _ = _ := (div_eq_mul_one_div _ _).symm

/-! ## Tests

`decodeFinal` reads back the key and the message from the blocks of a hash and its final counter:
the inputs of F (106 bytes), H (126), G (86), an exact BLAKE2s block, the empty message, T over
ten blocks (1210 bytes), and keyed BLAKE2b with 20- and 40-byte keys, the empty message among
them. The bytes are those of the tests of `Surface/Blake2.lean`. -/

namespace Test

/-- `n` test bytes `(mul * i + add) mod 256`. -/
def bytesOf (n mul add : ℕ) : Array UInt8 := (Array.range n).map fun i => (mul * i + add).toUInt8

/-- Whether `decodeFinal` reads `key` and `msg` back from their blocks and final counter. -/
def roundTrip (W : Type) [Word W] [DecidableEq W] (key msg : Array UInt8) : Bool :=
  let d : List (Vector W 16) := blocks key msg
  let tl := if key.size = 0 then msg.size else msg.size + bb W
  decodeFinal key.size d.dropLast (d.getLastD (block #[] 0)) (counter tl) == some (key, msg)

#guard roundTrip UInt32 #[] (bytesOf 106 13 7)
#guard roundTrip UInt32 #[] (bytesOf 126 13 7)
#guard roundTrip UInt32 #[] (bytesOf 86 13 7)
#guard roundTrip UInt32 #[] (bytesOf 64 13 7)
#guard roundTrip UInt32 #[] #[]
#guard roundTrip UInt64 #[] (bytesOf 1210 13 7)
#guard roundTrip UInt64 #[] #[]
#guard roundTrip UInt64 (bytesOf 20 31 1) #[]
#guard roundTrip UInt64 (bytesOf 40 31 1) #[]
#guard roundTrip UInt64 (bytesOf 20 31 1) (bytesOf 128 13 7)
#guard roundTrip UInt64 (bytesOf 40 31 1) (bytesOf 129 13 7)

end Test

end ROM.B6C
