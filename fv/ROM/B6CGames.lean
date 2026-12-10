import ROM.B6CSim
import VCVio.OracleComp.QueryTracking.RandomOracle.Commute

/-!
# B6-C: the games of the simulation bound

The definitions that the proof of `ROM.B6C.Simulates` shares: one experiment over honest hash
queries and the adversary's compression queries, and the handlers that turn it into the
compression experiment, into the experiment of the simulated adversary, and into the two games
between them.

Plan: `fv/plans/stretch-b6.md` (in Lean: the proof of the simulation bound).

- `xSpec`, `xExp`: the experiment after the sampling of `K` and `S`, with the hash evaluations of
  key generation, of the signing oracle and of the final verification as queries to the hash
  oracles (`embH`), and the compression queries of the adversary as queries to the compression
  oracles (`advX`).
- `rhoR`, `implR`: every honest hash is composed from compressions, and one lazily sampled
  compression function answers all compressions. This is the compression experiment.
- `sem`: a handler whose steps are programs over the table `tapeSpec`, run against a lazily
  sampled table.
- `progI`: an honest hash is one read of the table at its point, and a compression is a step of
  the simulator. This is the experiment of the simulated adversary.
- `progL`: `progI`, with a list of the table entries that the compression experiment samples
  during an honest hash and the simulator does not (`pts`): the chaining values inside a
  BLAKE2b hash, and the simulator's own answer at the final compression of a BLAKE2s hash.
- `progE`: `progL` with these entries sampled at the honest hash. `fill` samples the listed
  entries of a state of `progL`.
- `viewR`: the table of the compression function that a table of `progE` stands for.
- `Bad`: the table has two chains with one chaining value, an own answer of the simulator at a
  query that extends or completes a chain, or a BLAKE2s point that is not a call of F, H or G of
  the key (`Good2s`).
- `midCount`, `wtX`, `GoodX`: the cost of a query of the experiment in sampled chaining values of
  BLAKE2b, and the condition on its BLAKE2s points.
-/

open OracleSpec OracleComp ENNReal

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression

/-! ## The experiment -/

/-- The oracles of the experiment of the proof: uniform sampling, the hash oracles for the honest
parts, and the compression oracles for the adversary. -/
abbrev xSpec := unifSpec + (Oracle.hashSpec + compSpec)

/-- An honest hash evaluation: a query to the hash oracles. -/
def honQ (p : Point) : OracleComp xSpec p.Out := liftM (xSpec.query (.inr (.inl p)))

/-- The oracles of the idealized experiment inside `xSpec`. -/
def embH : QueryImpl Games.gameSpec (OracleComp xSpec) :=
  ⟨fun t => match t with
    | .inl n => liftM (xSpec.query (.inl n))
    | .inr p => honQ p⟩

/-- The signing oracle of the key `sk`, with its hash evaluations as queries to the hash
oracles. -/
def signX (sk : SecretKey) : QueryImpl Games.signSpec (OracleComp xSpec) :=
  ⟨fun M => simulateQ embH (Games.signingOracle sk M)⟩

/-- The oracles of a compression adversary inside `xSpec`, with the signing oracle. -/
def advX : QueryImpl advSpecC (OracleComp (xSpec + Games.signSpec)) :=
  ⟨fun t => match t with
    | .inl (.inl n) => liftM ((xSpec + Games.signSpec).query (.inl (.inl n)))
    | .inl (.inr x) => liftM ((xSpec + Games.signSpec).query (.inl (.inr (.inr x))))
    | .inr M => liftM ((xSpec + Games.signSpec).query (.inr M))⟩

/-- The experiment from a key: the adversary with the signing oracle, the verification of its
output, and the freshness check. -/
def xBody (A : Compression.Adversary) (sk : SecretKey) : OracleComp xSpec Bool := do
  let pk := sk.publicKey.encode
  let ((M, sig), signed) ← runWithLoggedOracle (signX sk) (simulateQ advX (A.main pk))
  let valid ← simulateQ embH (verify Hashes.oracle pk M sig)
  return valid && !signed.wasQueried M

/-- **The experiment of the proof**, after the sampling of `K` and `S`: key generation, then
`xBody` for its key. The public seed of the key is `S`. -/
def xExp (mode : Mode) (A : Compression.Adversary) (K : Vector UInt8 40) (S : Node) :
    OracleComp xSpec Bool := do
  let sk ← simulateQ embH (keyGen Hashes.oracle ⟨K⟩ S mode)
  xBody A { sk with S := S }

/-! ## The compression experiment -/

/-- The honest hashes composed from compressions. -/
def rhoR : QueryImpl xSpec (OracleComp Compression.gameSpec) :=
  ⟨fun t => match t with
    | .inl n => liftM (Compression.gameSpec.query (.inl n))
    | .inr (.inl p) => (Hashes.compression : Hashes (OracleComp Compression.gameSpec)).query p
    | .inr (.inr x) => liftM (Compression.gameSpec.query (.inr x))⟩

/-- The handler of the compression experiment: the honest hashes are composed from compressions,
and a lazily sampled compression function answers all compressions. -/
noncomputable def implR : QueryImpl xSpec (StateT compSpec.QueryCache ProbComp) :=
  compSpec.romImpl ∘ₛ rhoR

/-! ## Handlers over the table -/

/-- An entry of the table. -/
abbrev TapePt := tapeSpec.Domain

/-- The table entry of the simulator's own answer at a compression query. -/
abbrev ownPt (x : Compression.Query) : TapePt := .inr (.inl x)

/-- The table entry of the chaining value of a chain. -/
abbrev midPt (c : ChainPt) : TapePt := .inr (.inr c)

/-- The semantics of a handler whose steps are programs over the table: uniform sampling passes
through, and a step runs against the lazily sampled table. -/
noncomputable def sem {σ : Type}
    (h : QueryImpl (Oracle.hashSpec + compSpec) (StateT σ (OracleComp tapeSpec))) :
    QueryImpl xSpec (StateT (σ × tapeSpec.QueryCache) ProbComp) :=
  ⟨fun t => match t with
    | .inl n => (liftM (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) :
        StateT (σ × tapeSpec.QueryCache) ProbComp (unifSpec.Range n))
    | .inr t => StateT.mk fun st => do
      let r ← (simulateQ tapeSpec.randomOracle ((h t).run st.1)).run st.2
      pure (r.1.1, (r.1.2, r.2))⟩

/-- The handler of the experiment of the simulated adversary: an honest hash is the table entry
of its point, and a compression is a step of the simulator. -/
def progI : QueryImpl (Oracle.hashSpec + compSpec) (StateT SimCore (OracleComp tapeSpec)) :=
  ⟨fun t => match t with
    | .inl p => (liftM (tFin p) : StateT SimCore (OracleComp tapeSpec) p.Out)
    | .inr x => simStep x⟩

/-- The chains of the proper prefixes of the blocks `d`, from the initial state of key length
`kk`: the chaining values inside a hash with these blocks. -/
def midPts (kk : ℕ) (d : List (Vector UInt64 16)) : List TapePt :=
  (List.range (d.length - 1)).map fun i => midPt (kk, d.take (i + 1))

/-- The table entries that the compression experiment samples during an honest hash at `p` and
that the simulator does not: the chaining values inside a BLAKE2b hash, and the simulator's own
answer at the final compression of a BLAKE2s hash whose first block is presampled. -/
def pts (pre : List (Vector UInt32 16 × Vector UInt32 8)) : Point → List TapePt
  | .blake2s msg =>
    match (blocks #[] msg : List (Vector UInt32 16)) with
    | [b, m₂] =>
      match pre.lookup b with
      | some h => [ownPt (.blake2s ⟨h, m₂, counter msg.size, true⟩)]
      | none => []
    | _ => []
  | .blake2b msg => midPts 0 (blocks #[] msg)
  | .blake2bKey40 key msg => midPts 40 (blocks key.toArray msg)
  | .blake2bKey20 key msg => midPts 20 (blocks key.toArray msg)

/-- The state of the two games between the experiments: the core of the simulator and the list of
the table entries that are still to sample. -/
abbrev GCore := SimCore × List TapePt

/-- The lazy game: `progI`, where an honest hash also lists the entries of `pts`. -/
def progL : QueryImpl (Oracle.hashSpec + compSpec) (StateT GCore (OracleComp tapeSpec)) :=
  ⟨fun t => match t with
    | .inl p => StateT.mk fun st => do
      let r ← tFin p
      pure (r, (st.1, st.2 ++ pts st.1.pre p))
    | .inr x => StateT.mk fun st => do
      let r ← (simStep x).run st.1
      pure (r.1, (r.2, st.2))⟩

/-- The eager game: `progL`, where an honest hash samples the entries of `pts` instead of listing
them. -/
def progE : QueryImpl (Oracle.hashSpec + compSpec) (StateT GCore (OracleComp tapeSpec)) :=
  ⟨fun t => match t with
    | .inl p => StateT.mk fun st => do
      tapeSpec.queryAll (pts st.1.pre p)
      let r ← tFin p
      pure (r, st)
    | .inr x => StateT.mk fun st => do
      let r ← (simStep x).run st.1
      pure (r.1, (r.2, st.2))⟩

/-- Sampling the listed entries of a state of the lazy game. -/
noncomputable def fill (st : GCore × tapeSpec.QueryCache) :
    ProbComp (GCore × tapeSpec.QueryCache) := do
  let z ← (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll st.1.2)).run st.2
  pure ((st.1.1, []), z.2)

/-! ## The compression function of a table -/

/-- The chaining value `h` is the end of the chain `ch` in the table `c`: an initial state of
BLAKE2b-512 for the empty chain with key length 0, 20 or 40, or the table entry of the chain. -/
def IsCV (c : tapeSpec.QueryCache) (ch : ChainPt) (h : Vector UInt64 8) : Prop :=
  (ch.2 = [] ∧ (ch.1 = 0 ∨ ch.1 = 20 ∨ ch.1 = 40) ∧ h = initState ch.1 64) ∨
    c (midPt ch) = some h

/-- The compression `x` extends the chain `ch` by a block, or completes a message after it. -/
def Shape (ch : ChainPt) (x : Input UInt64) : Prop :=
  (x.f = false ∧ x.t = counter (bb UInt64 * (ch.2.length + 1))) ∨
    (x.f = true ∧ ((decodeFinal ch.1 ch.2 x.m x.t).bind fun km => pointB km.1 km.2).isSome)

open Classical in
/-- **The compression function of a table.** The answer at a BLAKE2s compression is that of the
simulator: the presampled value, or the BLAKE2s answer completed with the own answer, or the own
answer. The answer at a BLAKE2b compression at the end of a chain of the table is the chaining
value of the longer chain, or the BLAKE2b answer at the message that it completes; at every other
compression it is the own answer. -/
noncomputable def viewR (pre : List (Vector UInt32 16 × Vector UInt32 8))
    (c : tapeSpec.QueryCache) : compSpec.QueryCache := QueryCache.ofFn fun x =>
  match x with
  | Compression.Query.blake2s x =>
    if x.h = initState 0 32 ∧ x.t = counter 64 ∧ x.f = false then
      match pre.lookup x.m with
      | some v => some v
      | none => c (ownPt (.blake2s x))
    else if x.f = true then
      match pre.find? (fun e => decide (e.2 = x.h)) with
      | some (b, _) =>
        match decodeFinal 0 [b] x.m x.t with
        | some (_, msg) =>
          (c (.inl (.blake2s msg))).bind fun r =>
            (c (ownPt (.blake2s x))).map fun v => completeS r v
        | none => c (ownPt (.blake2s x))
      | none => c (ownPt (.blake2s x))
    else c (ownPt (.blake2s x))
  | Compression.Query.blake2b x =>
    if h : ∃ ch, IsCV c ch x.h then
      let ch := Classical.choose h
      if x.f = true then
        match (decodeFinal ch.1 ch.2 x.m x.t).bind fun km => pointB km.1 km.2 with
        | some p => (c (.inl p)).map fun r => wordsOf UInt64 (outBytes p r)
        | none => c (ownPt (.blake2b x))
      else if x.t = counter (bb UInt64 * (ch.2.length + 1)) then c (midPt (ch.1, ch.2 ++ [x.m]))
      else c (ownPt (.blake2b x))
    else c (ownPt (.blake2b x))

/-! ## The bad event -/

/-- The BLAKE2s message is a call of F, H or G of the key with public seed `S`, as far as the
simulator needs: it has two blocks, and its first block is one of `firstBlocks S`. -/
def Good2s (S : Node) (msg : Bytes) : Prop :=
  ∃ b m₂, (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] ∧ b ∈ firstBlocks S

/-- **The bad event** of a table, for the public seed `S`: two chains with one chaining value; an
own answer of the simulator at a BLAKE2b compression that extends or completes a chain of the
table; or a BLAKE2s point that is not a call of F, H or G of the key. -/
def Bad (S : Node) (c : tapeSpec.QueryCache) : Prop :=
  (∃ ch₁ ch₂ v, ch₁ ≠ ch₂ ∧ IsCV c ch₁ v ∧ IsCV c ch₂ v) ∨
  (∃ x ch, c (ownPt (.blake2b x)) ≠ none ∧ IsCV c ch x.h ∧ Shape ch x) ∨
  (∃ msg, c (.inl (.blake2s msg)) ≠ none ∧ ¬ Good2s S msg)

/-! ## Costs -/

/-- The number of chaining values inside the hash at a point: one less than the number of its
blocks for BLAKE2b, and none for BLAKE2s. -/
def midCount : Point → ℕ
  | .blake2s _ => 0
  | .blake2b msg => (blocks #[] msg : List (Vector UInt64 16)).length - 1
  | .blake2bKey40 key msg => (blocks key.toArray msg : List (Vector UInt64 16)).length - 1
  | .blake2bKey20 key msg => (blocks key.toArray msg : List (Vector UInt64 16)).length - 1

/-- The cost of a query of the idealized experiment: the chaining values inside a hash. -/
def wtH : Games.gameSpec.Domain → ℕ
  | .inl _ => 0
  | .inr p => midCount p

/-- The condition on a query of the idealized experiment: a BLAKE2s point is a call of F, H or G
of the key with public seed `S`. -/
def GoodH (S : Node) : Games.gameSpec.Domain → Prop
  | .inr (.blake2s msg) => Good2s S msg
  | _ => True

/-- The cost of a query of the experiment of the proof: the chaining values inside an honest
hash, and one for a BLAKE2b compression of the adversary. -/
def wtX : xSpec.Domain → ℕ
  | .inr (.inl p) => midCount p
  | .inr (.inr (.blake2b _)) => 1
  | _ => 0

/-- The condition on a query of the experiment of the proof: an honest BLAKE2s point is a call of
F, H or G of the key with public seed `S`. -/
def GoodX (S : Node) : xSpec.Domain → Prop
  | .inr (.inl (.blake2s msg)) => Good2s S msg
  | _ => True

end ROM.B6C
