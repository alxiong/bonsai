# Lean components that are not routine

Part of the [formal verification plan](../PLAN.md). Read with: [layout.md](layout.md).

1. **Oracle infrastructure from VCVio.** Caching, logging and counting handlers, the program logic for game hops, and VCVio's identical-until-bad lemmas ([VCVio map](#vcvio-map)).
2. **Decoder for domain separation (ENC2, R1).** `decode : Bytes → Option Call` with `decode (encode c) = some c` for every role. Injectivity across roles follows without pairwise case analysis.
3. **Ghost-instrumented games.** Events refer to honest values and to whether each one is hidden. The games run the specification with a handler that records this information. `ROM/Collision.lean` has the handler `ownedRomImpl`: hash queries carry an owner, and the handler logs each sampled point with the owner of the sampling query. `ROM/Instrumented.lean` has the experiment `instrumented mode A pre post` over such queries, with an honest phase before the adversary and one after the verification. Projection lemmas show that the log and the phases do not change the distribution of the transcript (`map_run_simulateQ_ownedRomImpl`, `instrumented_transcript_evalDistEq`), and the query accounting gives at most `q` non-honest hash queries and `qs` signing-log entries. The log records who sampled an entry, not who read it; events on hidden values need a further record of what the signing answers disclose ([organization in Lean](proof-direct.md#organization-in-lean)).
4. **Hidden freshness (R2).** Program equivalences that swap independent samplings, and an up-to-bad lemma. Game hops are stated as $\Pr[G_i] \le \Pr[G_{i+1}] + \varepsilon$, because subtraction in `ENNReal` is truncated. `ROM/Presample.lean` proves that sampling in advance does not change the output distribution under `romImpl` (`run'_bind_const_evalDistEq`); VCVio's commutation lemmas are for `randomOracle` without the uniform-sampling summand. The collision events need no hidden freshness: they use the potential argument of `ROM/Collision.lean` (VCVio's `expected_credit_of_increments`). The key derivations use oblivious honest storage (`ROM/Oblivious.lean`, [the key hops](proof-direct.md#the-key-hops)). Chain values and FORS secrets use label games of Bonsai's own, with deferred draws and one potential (`ROM/LabelGames.lean`, `ROM/Deferred.lean`, [the hidden-input events](proof-direct.md#the-hidden-input-events)). Both are proven for both key modes.
5. **Adaptive coverage (B3).** An expectation over histories inside an oracle computation. `ROM.prEvent_keptHit_le` (`ROM/CoverageLemma.lean`) bounds the probability that a history of at most $n$ entries, the tags that satisfy a predicate `keep` at class points sampled by honest queries, covers the tag at some class point sampled by a non-honest query: at most $q$ times `ROM.avgCov₂ drawC drawH covered n []`, the coverage of one candidate by $n$ independent draws of the law conditioned on `keep`. The bound on the length of the history is part of the event, and the lemma has no freshness hypothesis. Its potential `ROM.keptPot` is, for each candidate, the probability that the history extended to $n$ entries by independent draws covers it; `ROM.expected_keptPot_le` bounds its final expectation by induction on the computation with its query budget, and monotonicity of coverage is used once, at the end. `ROM.prEvent_coveredHit_le` is the case in which every tag is kept, with the bound $q$ times `ROM.avgCov draw covered n []`. For uniform laws, a bound on NUM2's `avgCoveredFraction` is a bound on `ROM.avgCov₂` (`ROM.Coverage.avgCov₂_le_of_live`). The side events of the coverage bound, a guessed randomizer, a guessed first-stage digest and a collision of the first stage, are instances of the pair lemma `ROM.prEvent_pairHit_le` (`ROM/CoveragePairs.lean`). Regular keys keep only the live honest digests in the history, and use a potential over whole signing queries for the guessed randomizers (`ROM/CoverageRegularGuess.lean`, [regular keys](proof-coverage.md#regular-keys)). Proven for both key modes (`ROM.coverageBound_custody`, `ROM.coverageBound_regular`).
6. **Extraction on function tables.** The extraction lemmas and `Bonsai.extraction` (`Bonsai/Extraction.lean`) hold for an arbitrary hash family `H : Hashes Id`, a function table, and compare the values that verification computes from a signature with the honest structure. `Bonsai/Natural.lean`, `ROM/Bridge.lean` and `ROM/Instrumented.lean` connect the oracle run to them: the specification functions are natural in the hashes (`Bonsai.Natural`, above the ROM line), the final cache of a run agrees with a table, a win is a forgery under every such table (`forgery_of_wins`, `forgery_of_wins_instrumented`), and the evaluations of `verify` are cached (`verifyTrace_mem_cache`, with `Surface/Spec/Trace.lean`).
7. **Certified numerics (NUM2, NUM3).**
   - **ITSR:** factorial-moment bounds and their Poisson counterparts as exact rationals, finished by `norm_num`. Powers like $(1 - 2^{-23})^{2^{21}}$ are bounded analytically, not expanded.
   - **Slice cardinality:** $\lvert S_{53,8,232} \rvert$ is an exact dynamic program over GMP-backed `Nat`, checked by kernel reduction.
8. **Trusted base of decision procedures.** In Lean v4.36, each use of `native_decide` or of `bv_decide` (when it calls the SAT solver) adds an auxiliary axiom of its own to the theorem, `<decl>._native.native_decide.ax_…` or `<decl>._native.bv_decide.ax_…`, in place of the `Lean.ofReduceBool` of earlier versions. The release check of [CI](review-guide.md#ci) accepts only `propext`, `Classical.choice` and `Quot.sound`, so it rejects them in a release theorem's dependencies. Kernel evaluation (`decide +kernel`) adds no axiom. The BLAKE2 RFC vectors are `#guard` checks, not proofs.
9. **Compositional finish only.**
   - two-stage adversaries whose first stage commits to tweaks;
   - hybrid arguments indexed by chain position;
   - reductions as adversary transformers, with lemmas on their query counts.
10. **Roadmap report.** `Roadmap/Attr.lean` defines the attribute `@[roadmap "ID"]`, which tags a constant with one identifier, and the command `#roadmap_report`. The command walks the constants in the type and value of each tagged constant, through untagged constants of the project's modules, until it reaches other tagged constants, and logs one line `U -> V` per pair of identifiers in the format of `fv/roadmap.edges`; `#roadmap_report nodes` lists the tagged constants. It sees the tags of the modules the current file imports, and it never fails (advisory, [CI](review-guide.md#ci)).

## VCVio map

VCVio revision `258e173c` (Lean v4.36.0). Paths are relative to `.lake/packages/VCVio`. No VCVio, PolyFun or cslib module ships prebuilt; Mathlib comes from its cache. A downstream file compiles the closure of its imports on first build, so it imports leaf modules, never `VCVio` (977 modules) or anything under `HashSig/` (`HashSig.SLHDSA.Security.CoverageBound` alone pulls 161 VCVio and 73 HashSig modules).

### Imports

| Purpose | Import | VCVio modules in closure |
| --- | --- | --- |
| `OracleComp`, `simulateQ`, `𝒟[…]`, `Pr{…}[…]` | `VCVio.OracleComp.EvalDist` | 31 |
| union and up-to-bad bounds on one computation | `VCVio.EvalDist.ProbabilityBounds` | 7 |
| `SampleableType`, `$ᵗ` | `VCVio.OracleComp.Constructions.SampleableType.Basic` | 33 |
| lazy random oracle, `romImpl`, `ProbCompRuntime.rom` | `VCVio.OracleComp.QueryTracking.RandomOracle.Simulation` | 53 |
| query bounds | `VCVio.OracleComp.QueryTracking.QueryBound.Basic` | 26 |
| identical until bad, `StateT σ ProbComp` handlers | `VCVio.OracleComp.SimSemantics.StateT.UntilBad` | 33 |
| identical until bad, total variation and coupling | `VCVio.ProgramLogic.Relational.SimulateQ.UntilBad`, `….UntilBadCoupling` | 41 |
| `SignatureAlg`, EUF-CMA, SUF-CMA, `RomQueryBound` | `VCVio.CryptoFoundations.SignatureAlg.RomQueryCount` | 65 |
| hidden seeds, relabelling, deferred sampling | `VCVio.OracleComp.QueryTracking.RandomOracle.{HiddenSeed,Relabel,Defer,JointPotential}` | at most 78 |
| FORS coverage combinatorics | `VCVio.CryptoFoundations.HardnessAssumptions.KeyedHash.Covering` | 68 |

### Core types

- `OracleSpec ι := ι → Type v`; `A →ₒ B` is one oracle; `spec₁ + spec₂ : OracleSpec (ι₁ ⊕ ι₂)` (`VCVio/OracleComp/OracleSpec.lean`).
- `OracleComp spec : Type w → Type (max u v w)` is `PFunctor.FreeM spec.toPFunctor`. A scheme over `m : Type → Type` instantiates at `OracleComp spec` when the index and answer types live in `Type`.
- `QueryImpl spec m` is a structure with `toFun : (x : spec.Domain) → m (spec.Range x)`; `simulateQ impl : OracleComp spec α → r α` (`VCVio/OracleComp/SimSemantics/{QueryImpl/Basic,SimulateQ}.lean`). `HasQuery spec m` is the query capability that VCVio's SLH-DSA is written against.
- The random-oracle model runs `OracleComp (unifSpec + hashSpec)`. Bonsai's four oracles are one spec, `Surface.Oracle.hashSpec : OracleSpec Point` (`Surface/Oracle.lean`), indexed by the oracle point (primitive, key where it has one, input bytes) with the dependent range `Point.Out`, 20 or 64 bytes. `Hashes.oracle` makes each primitive one query. VCVio's SLH-DSA uses the same shape (`publicHashSpec` in `HashSig/SLHDSA/Oracle.lean`).
- Instances the oracle needs: `[DecidableEq ι]` on inputs and `∀ t, SampleableType (spec.Range t)`. `SampleableType` exists for `Fin n` (`NeZero n`), `α × β`, `Vector α n`, `Fin n → α`, every nonempty `FinEnum` (Mathlib gives `UInt8` and `BitVec n`), and sums of specs. There is no bundled `Fintype`/`Inhabited` class on specs; answer-type data are hypotheses on `spec.Range t` (VCVio `AGENTS.md`, gotcha 12).
- Probability is a Mathlib `Measure`: `𝒟[mx]` (`evalDist`), `Pr{let x ← mx}[p x]` (`prEvent`, valued in `ℝ≥0∞`), `prFail`, `mx =ᵈ my`, `support`. The discrete API (`probOutput`, `Pr[= x | mx]`, `PMF`) is gone. Direct `𝒟[…]` on `OracleComp spec` needs `[OracleSpec.AnswerMeasure spec]`; games under `ProbCompRuntime.rom` evaluate in `ProbComp` and need none.

### Handlers and query bounds

| Declaration | File (`VCVio/OracleComp/QueryTracking/`) |
| --- | --- |
| `QueryImpl.withCaching`, `OracleSpec.QueryCache`, `withCaching_run_some`/`_none` | `CachingOracle.lean`, `Structures.lean` |
| `QueryImpl.withLogging`, `QueryLog`, `QueryLog.wasQueried` | `LoggingOracle/Core.lean`, `Structures.lean` |
| `QueryImpl.withCounting`, `withCost`, `countingOracle` | `CountingOracle/Core.lean` |
| `QueryImpl.withProgramming` (sets a flag on a programmed miss), `withCachingTrackingPolicy` | `ProgrammingOracle.lean` |
| `OracleSpec.randomOracle := uniformSampleImpl.withCaching : QueryImpl spec (StateT spec.QueryCache ProbComp)`, `randomOracle.run_eq` | `RandomOracle/Basic.lean` |
| `OracleSpec.romImpl`, `ProbCompRuntime.rom hashSpec (cache := ∅)` | `RandomOracle/Simulation.lean` |
| `randomOracle.evalDist_simulateQ_run_bind_simulateQ_run_swap` (two runs commute) | `RandomOracle/Commute.lean` |
| `evalDist_simulateQ_randomOracle_run'_empty_eq_uniformTable` (lazy = eager, finite domain only) | `RandomOracle/EagerTable.lean` |
| `IsQueryBound`, `IsQueryBoundP oa p n`, `IsTotalQueryBound`, `IsPerIndexQueryBound` | `QueryBound/Basic.lean` |

An adversary's budget is `UnforgeableAdversary.RomQueryBound adv qh qs`: for every public key, `IsQueryBoundP (adv.main pk) IsHashQuery qh ∧ IsQueryBoundP (adv.main pk) IsSignQuery qs` (`VCVio/CryptoFoundations/SignatureAlg/RomQueryCount.lean`). Hashes of key generation, signing and verification are not charged to it.

### Identical until bad and game hops

- **Fundamental lemma.** `QueryImpl.AgreeUntilBad impl₁ impl₂ bad` for `impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)`: from every non-bad state, both steps give every event conjoined with a non-bad post-state the same mass. With `PreservesInv impl bad` (bad states stay bad), `AgreeUntilBad.prEvent_simulateQ_run_le_add_bad_left` gives `Pr[P in run₁] ≤ Pr[P in run₂] + Pr[bad in run₁]`; `…_right`, `…_and_not_bad_eq`, `…_bad_eq`, `.add` (summand by summand), `.extendState` (shared bookkeeping state) and `DominatedUntilBad` (one-sided, across a state map) complete it (`VCVio/OracleComp/SimSemantics/StateT/UntilBad.lean`).
- **Total variation and coupling forms.** `OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run'_le_prEvent_bad`, its ε-perturbed form `…_le_queryBoundP_mul_add_prEvent_bad` (`VCVio/ProgramLogic/Relational/SimulateQ/UntilBad.lean`), and for different state types `relTriple_simulateQ_run_until_bad` and `prEvent_simulateQ_run_le_add_prEvent_bad` (`…/UntilBadCoupling.lean`).
- **One computation.** `prEvent_le_prEvent_add_of_prEvent_and_not_le`; union bounds `prEvent_or_le`, `prEvent_exists_finset_le`, `prEvent_exists_le`, `prEvent_exists_le_card_mul` (`VCVio/EvalDist/ProbabilityBounds.lean`).
- **Hops.** `game_trans` chains `=ᵈ`; `measureETVDist_triangle`; `prEvent_le_prEvent_add_measureETVDist`. Independent samplings swap by `OracleComp.evalDist_bind_bind_swap` (`VCVio/OracleComp/EvalDist/Measure.lean`).

### Signatures

`SignatureAlg m M PK SK S` has fields `keygen`, `sign pk sk msg : m S`, `verify` (`VCVio/CryptoFoundations/SignatureAlg.lean`). The adversary is `main : PK → OracleComp (spec + (M →ₒ S)) (M × S)`; `runWithSigningOracle` answers signing queries by `QueryImpl.withLogging ⟨sign pk sk⟩`. `unforgeableExperiment` returns `!log.wasQueried msg && verified`; `unforgeableAdvantage runtime adv : ℝ≥0∞` is its mass on `true` under `runtime`, `ProbCompRuntime.rom hashSpec` in the ROM. `strongUnforgeableExperiment` checks the exact pair instead, and `unforgeableAdvantage_le_strongUnforgeableAdvantage` relates the two. `sign` has no failure case, so Bonsai's exhausted search is `S := Option Sig`.

### Deterministic combinatorics

- Merkle: `climbM_merkleRootM_cases` (`VCVio/CryptoFoundations/MerkleTree/Addressed/NatIndexed/Collision.lean`): a climb and an honest root of height `hp` that agree give the honest leaf and path, or two `nodeHash` queries at one (height, index) with equal answers and different children. Generic in the monad and the per-tree height. `opening_unique_of_queryInjectiveOn` (`…/Addressed/Uniqueness.lean`) is the injective-on-transcript form.
- Hash chains: `foldlM_eq_some_same_or_first_merge` (`VCVio/CryptoFoundations/HashChain/Extraction.lean`); `same_payload_or_first_merge_or_earlier` (`…/HashChain/Antichain.lean`) for any `IsAntichain` set of accepted digit vectors, which covers WOTS+C's fixed digit sum.
- Encodings: target-sum encoding and first-success retry laws (`VCVio/CryptoFoundations/IncomparableEncoding/{TargetSum,Retry}.lean`).

### SLH-DSA as reference

The SLH-DSA development is FIPS-shaped: `SLHDSA.Params` has one tree height `hp` for every layer, WOTS+ with checksum, a single `H_msg` and the FIPS address. It does not express layer heights 8, 8, 16, the two-stage digest or WOTS+C. `HashSig/SLHDSA/C13/` has WOTS+C and FORS+C algorithms and correctness only, with no security proof. The generic `VCVio/` modules it builds on are reusable as they are; its own files are templates.

| Bonsai item | Generic modules (reuse) | SLH-DSA instance (template) |
| --- | --- | --- |
| Top statement | `SignatureAlg`, `ProbCompRuntime.rom` | `HashSig/SLHDSA/Security/Target.lean` (`romScheme`, `SecurityTarget`, `securityBound`); `CoverageBound.lean` (`securityTarget_two_one`) |
| G−1 to G2 (seeds, secrets and randomizers become independent) | `RandomOracle/HiddenSeed.lean`: `SecretEncoding`, `realImpl` vs `idealImpl`, `prEvent_realImpl_le_add_mul` (loss `q · ε` over the queries at encodable points) | `SeedCoupling.lean`, `SeedCouplingBound.lean` |
| RB-R2 hidden freshness | `RandomOracle/Relabel.lean` (`CanonicalGraph`: lazily drawn node labels, loss `Conflict`), `Defer.lean` (deferred draws, end fill), `Undisclosed.lean` (an undrawn cell is guessed with probability `1/|R|`), `JointPotential.lean` (one potential charging conflicts and target collisions at `2 · #entries / |R|`) | `NodeGraph.lean` (`slhGraph`), `HiddenCells.lean`, `HiddenUndrawn.lean`, `JointBound.lean` |
| Events of the game sequence (RB-CLASS) | — | `RomDescentSecret.lean` (`TargetCollision`, `HiddenHit`, `ItsrCovered` and the per-layer case lemmas), `RomSchemeBridge.lean` (`bad_event_of_strongWins_romSchemeRun`), `RomSchemeUnion.lean` |
| RB-B3 adaptive coverage, NUM2 | `KeyedHash/Covering.lean` (`weightedTargetCoverBound`, `CacheCovered`), `RandomOracle/ClassIndexedTape.lean` | `CoverageRun.lean`, `CoverageBound.lean` (`prEvent_idealDraw_runItsrCovered_le`), `DigestTransport.lean` (bytes to abstract digest) |

`CanonicalGraph` and `SecretEncoding` answer every node and every derivation in one type `R` and require distinct nodes to have distinct oracle points (`pt_inj`). Bonsai's 20-byte F, H and T nodes form one graph; the 64-byte oracles stay outside it.
