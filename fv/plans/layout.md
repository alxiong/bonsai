# Project layout

Part of the [formal verification plan](../PLAN.md). Read with: [review-guide.md](review-guide.md) (CI), [roadblocks.md](roadblocks.md) (the register).

The layout separates what a reviewer must read from what the checker verifies. Three kinds of file need human inspection:

- the specification;
- the definitions that the theorems talk about (games, notions, the oracle declaration);
- the statements of the theorems.

All of them live in `Surface/`, which contains no proofs, apart from three examples that illustrate `Surface/Oracle.lean`, and is guarded by `fv/REVIEWED` ([CI](review-guide.md#ci)). The refinement statements and the definitions they rest on live in six hand-written files of `Refinement/`, which `fv/REVIEWED` also guards. Everything else is proof, and its correctness is the kernel's job.

Each file of `Surface/` opens with a module docstring that introduces the file without the plan files: what it defines, why it exists, how it relates to the other files of `Surface/` and to the sections of `docs/spec.md`, and the design choices that a reviewer must know. The statement and game files (`Statements.lean`, `Games.lean`, `Notions.lean`, `Oracle.lean`, `Assumptions.lean`, `Compression.lean`) say in their docstrings what is claimed, with the constants of the release theorems. A line `Plan:` names the plan files that the docstring draws on.

```
fv/
  lakefile.toml              -- libraries BonsaiSpec and BonsaiProofs, executables vectors and tracedump; requires VCVio
  lean-toolchain             -- the toolchain VCVio pins (leanprover/lean4:v4.36.0)
  lake-manifest.json         -- exact revisions of VCVio, Mathlib and their dependencies
  scripts/ci_checks.py       -- the source-text gates of review-guide.md (CI)
  REVIEWED                   -- hashes of the reviewed Surface/ files and of the trusted Refinement/ files (review-guide.md)
  roadmap.edges              -- Figure 1 edges plus the departures in review-guide.md (advisory)
  Surface/                   -- the human-review surface: definitions and statements, no proofs
    Spec/                    -- executable Bonsai specification, generic in `Hashes m`
      Bytes.lean             -- byte strings (`Bytes`, `Node`, `Digest512`), big-endian words, bit extraction
      Params.lean            -- constants, labels, the parameter block P; sizes and offsets as expressions in the parameters (spec sections 2, 7)
      Address.lean           -- the 22-byte address encoding and the table of the seven address types (spec section 3); `HypertreeIndex`, `position`
      Hash.lean              -- `Hashes m` with its one field `query`, the roles F, H, T, G and the keyed derivations; `MasterKey` with `skSeed` and `skPrf`
      Digest.lean            -- the two-stage digest D(I(·)), the FORS indices (`ForsIndices`) and the position J
      Counter.lean           -- `smallestCounter`: the search over the counters 0 to 2^32 − 1, for the randomizer and for a one-time counter
      Keys.lean              -- `Seeds` (the mode, S, SK.seed and SK.prf) and `SecretKey`
      Merkle.lean            -- `AuthPath`; `subtree` (root and path from all leaves), `prunedSubtree` (the same from the leftmost leaves and given right siblings), `rootFromPath` (root from one leaf and its path)
      Pruning.lean           -- live positions of regular keys (`isLive`, `acceptsPosition`) and the height that a key builds in a tree (`builtHeight`)
      Wots.lean              -- WOTS+C: digit hash and digits (`isLeadingBitZero`, `qualifies`), chains, the one-time key (`otsLeaf`), `otsSign` with its counter search (`otsCounter`), `otsPublicKeyFromSig`
      Fors.lean              -- FORS: `ForsProof`, the secrets, leaves, parents and public key, `forsSign`, `forsPublicKeyFromSig`
      Xmss.lean              -- one tree and one layer: `XmssSig`, `treeParent`, `derivedSibling`, `xmssTree`, `xmssSign`, `xmssRootFromSig`
      Signature.lean         -- `Signature`, and the codec of signatures and public keys (spec section 7)
      KeyGen.lean            -- `deriveSeeds` from the master key K, and `keyGen` (spec section 4)
      Sign.lean              -- `sign`: the randomizer search, then FORS and the three layers; `none` when a counter search is exhausted (spec section 5); `signedNode`
      Verify.lean            -- `verifySignature` and `verify`, total on byte strings (spec section 6)
      Trace.lean             -- verification that also returns every oracle call
      Concrete.lean          -- the entry points at BLAKE2: `Surface.Spec.Concrete.{keyGen, sign, verify, …}`
    Assumptions.lean         -- the list of everything that the release statements assume, with the file that states each assumption; `signingBudget` (assumptions.md)
    Blake2.lean              -- RFC 7693 BLAKE2s and BLAKE2b, executable
    Compression.lean         -- B6-C: the two ideal compression functions, BLAKE2 composed from them (`Hashes.compression`), the experiment with them and its release statements `CustodyBoundC`, `RegularBoundC` (stretch-b6.md)
    Games.lean               -- adversary type, query counting with the convention on the cost, the EU-CMA experiment and the advantage
    Notions.lean             -- D4 to D14 as standard-model experiments and advantages; Bonsai's collection with the tweak (role, address), its members, the keyed functions and ITSR: the rows of assumptions.md
    Oracle.lean              -- the ROM declaration (assumptions.md); the only file that introduces oracles; a reading guide to VCVio with compiled examples (`Oracle.Demo`)
    Statements.lean          -- the security parameter `securityBits`; release statements and the other headline statements, as `def … : Prop`; `StandardModel`, the form of T6-B, with `advantageAt`
  Roadmap/                   -- standard-model proofs, parametric; must not import Oracle or ROM/
    Attr.lean                -- the attribute @[roadmap "ID"] and #roadmap_report; imports only Lean
    Counts.lean              -- COUNTS: the target counts of Table 2 (review-guide.md)
    L1.lean                  -- L1: encoding antichain, for an abstract encoding
    L2.lean                  -- L2: chain composition
    Chain.lean               -- CHAIN: chain extraction
    L3.lean                  -- L3: Merkle path extraction; `node`, `fold`, `PathCollision`
    L4.lean                  -- L4: hypertree extraction
    L5.lean                  -- L5: FORS extraction
    T1.lean                  -- T1: WOTS-TW over a collection (`Scheme`, `Scheme.Lawful`); the extraction for one instance: `forgery_cases`
    WotsGames.lean           -- the game of D2 for d instances of WOTS-TW, its hybrids, and the adversaries against SM-UD, SM-TCR and SM-PRE
    T2Hybrid.lean            -- the hybrid argument of T2: `prEvent_smUd_udRed`, `game_zero_le`
    T2Final.lean             -- the last hybrid of T2: `game_last_le`
    T2.lean                  -- T2: `Scheme.advantage_le`
    T8.lean                  -- the WOTS+C layer (`Counter`, `Counter.Lawful`), its game, and the adversaries against S-TCR(Prop) and WOTS-TW
    T8Proof.lean             -- T8: `Counter.advantage_le`
    WotsCounts.lean          -- the challenge queries of the reductions of T8 and T2, per signing query of the adversary
    L6.lean                  -- L6: SM-PRE from SM-DSPR and SM-TCR, the case of L7 without opening
    L7.lean                  -- L7: T-openPRE from SM-DSPR and SM-TCR: `openPreAdvantage_le`
    T6.lean                  -- planned, header only: T6 (compositional finish)
  Bonsai/                    -- Bonsai-specific standard-model proofs; must not import Oracle or ROM/
    -- the specification
    Enc.lean                 -- ENC1 to ENC4; the decoder of oracle points (R1); a point that decodes to a digit-hash call is a point of BLAKE2s: `blake2s_of_decode_G`
    Bits.lean                -- bits, digits and FORS indices: the one home of the lemmas about `bit`, `bits`, `digit`
    Positions.lean           -- `position`, the path `pathPos`, `sigLayer`, `Live`, live positions and the mask
    Sizes.lean               -- sizes and the offset table of spec section 7, with the numbers as the lemmas named `_val`; the number of live positions
    Codec.lean               -- the codec of signatures and public keys: `ReadsAt`, sizes, `decode_encode`, `verify_eq_true_iff` (namespace `Bonsai.SpecLemmas`)
    SpecLemmas.lean          -- counter search, Merkle trees and chains (through Roadmap.L2, L3 and L3P), signer and verifier components; imports Bits, Positions, Sizes and Codec
    L3P.lean                 -- L3P: extraction on a path through the pruned region of a regular key
    L1_wotsC.lean            -- L1 for WOTS+C: the fixed-sum slice (53, 8, 232) is an antichain
    Ots.lean                 -- OTS1, OTS2: one signed node and one accepted counter per one-time key
    Functional.lean          -- FUNC: `verify_sign`, the completeness of the specification
    Natural.lean             -- naturality of the specification: `Hashes.map`, the lemmas `map_fn`, `Natural g` and `natural_fn`
    -- extraction
    Honest.lean              -- the honest structure: the values an honest signer computes, per position
    Extraction.lean          -- a verifying signature shows one of the extraction events (RB-CLASS)
    EventSplit.lean          -- an extraction event is a collision of F, H or T, or a residual event
    Revealed.lean            -- revealed FORS secrets of a signing history; agreement with the coverage of NUM2; `UnrevealedSecret`
    -- the evaluations of the honest computations and of verification
    Logged.lean              -- logged runs: `trace`, `Evaluated`, and the predicates `Runs` (calls that a run evaluates) and `Logs` (a condition on every entry of a log, for entries of any type) with their rules
    Calls.lean               -- honest and forged calls of F, H and T: `HonestCall` names the calls that the key builds; `structureAt`, `structureOn` and their naturality
    Classify.lean            -- R5: every evaluation of keyGen, sign and the honest structure is classified
    Quiet.lean               -- the logged run of a natural computation: `quietLogging`, `Natural.logs_of_congr`, `Natural.logs_value`
    DigitCalls.lean          -- the digit-hash evaluations of key generation, the honest structure and `sign`: `AgreeOffG`, `DigitOk`
    MsgCalls.lean            -- the randomizer, I and D evaluations of key generation, the honest structure and `sign`: `AgreeOffMsg`, `MsgOk`
    SiblingCalls.lean        -- no honest call of H at the address of a derived sibling: `OffSibling`, from the classification (`Classified.offSibling`)
    HonestTrace.lean         -- the honest structure evaluates the honest calls of the collision events: `path_evaluated`
    ForgedTrace.lean         -- verification evaluates the forged calls of the collision events: `forged_evaluated`
    SecretCalls.lean         -- the honest structure evaluates the derivations of the one-time and FORS secrets
    Leakage.lean             -- LEAK: the observation of a hash call and of a run; `Leaks`; `leak`; `observation_sign`
    Sim.lean                 -- congruence of key generation, the honest structure and signing in the hash functions and the secrets: `RoleSim` for the public roles, `Sim`, `sim_of_off40`
    -- cells (RB-R2)
    FCalls.lean              -- calls of F as points: `fBytes`, the decoder `cellOf`, `IsCellPoint`, `secretCall`, `setPayload`
    CellNames.lean           -- cells named by the address of their call of F: the parent `par`, `chainCell`
    Cells.lean               -- the honest computations over cells addressed by name; conformance with the specification
    CellReads.lean           -- the cells that key generation, the honest structure and signing read: `Follows`, which is `Logs` for reads of cells
    CellsNatural.lean        -- naturality of the computations over cells: `Cells.map`, `map_cells_fn`
    CellsSim.lean            -- congruence of the computations over cells in the public roles (`PubSim`) and the cells they read
    HiddenCells.lean         -- the hidden cells of a key and a signing log: `HidChain`, `HidFors`, `Settled`, `Allowed`
    -- probability without oracles
    Prob.lean                -- PROB4 and PROB2 for uniform samples: acceptance probabilities and the exhaustion constants
    DigestUniform.lean       -- the position and FORS indices of a uniform digest are uniform
    Collection.lean          -- ENC4 for the collection of `Surface/Notions.lean`; WOTS-TW and WOTS+C at Bonsai: `wots`, `wotsC`, `wots_lawful`, `wotsC_lawful`, `search_wotsC`
    WotsBound.lean           -- T8 and T2 at Bonsai: `wotsC_advantage_le`
    T6B.lean                 -- the standard-model EU-CMA experiment for a hash family `H : Hashes Id`; the games with the signer's hash family as a parameter
    T6BKeys.lean             -- the key hops G−1 to G2 of T6-B: the three PRF adversaries, `game2`, `advantage_le_game2`
    T6BGame3.lean            -- `game3`: `game2` with the secrets and derived siblings sampled first; `hk`; the support facts and the extraction event of a win
    T6BSplit.lean            -- the nine events of the later hops on the outcome of `game3`; `advantage_le_events`
    ExtractionW.lean         -- the extraction with a full forgery against a one-time key: `WotsForgery`, `xmss_soundW`, `extractionW`
    T6BSplitW.lean           -- the split with `WotsForgeEv` and one exhaustion term `AnyExhaustedEv`: `prEvent_game3_le_exhausted`
    T6BExhaust.lean          -- the exhaustion term `exhaustion H mode`, independent of the adversary
    T6BItsr.lean             -- the ITSR adversary `redItsr`; `prEvent_covered_le`
    SeedSim.lean             -- congruence of the honest computations across two public seeds: `SeedSim`
    StageRun.lean            -- a natural computation over an observing family and over two families that agree under an invariant
    T6BPlant.lean            -- the first stage of the collision reductions: the honest structure through the oracles of SM-TCR, with a placeholder seed
    T6BColl.lean             -- the SM-TCR adversaries `plantRed` of H, T and F; `prEvent_treeColl_le` and its three companions
    T6BSib.lean              -- the adversary `redSibling` against SM-PRE with uniform targets; `prEvent_sibling_le`
    T6BWotsRed.lean          -- the adversary `redWots` against d instances of WOTS+C
    T6BWotsLazy.lean, T6BWotsStage.lean, T6BWotsCongr.lean, T6BWotsHonest.lean, T6BWotsSign.lean, T6BWots.lean -- its first stage, the coupling with `game3` and `prEvent_wotsForge_le`
    T6BFors.lean, T6BForsSign.lean, T6BForsWin.lean -- the T-openPRE adversary `redOpen`; `prEvent_unrevealed_le'` and its bound through L7
    T6BAssembly.lean         -- the bounds of the events added: `advantage_le_of`
    T6BMain.lean             -- T6-B: `bound`, `advantage_le`, with the table of hops, terms and adversaries
    T6BCountsScope.lean, T6BCounts.lean, T6BCountsOpen.lean -- the targets of the SM-TCR, T-openPRE and SM-PRE-with-uniform-targets adversaries are at most q4 to q8 and q_sib
    T6BCountsWots.lean       -- the WOTS+C term: q_G instances and S-TCR targets, q2 SM-UD and SM-PRE targets, q3 SM-TCR targets
    T6BQueries.lean          -- the PRF adversary for K makes at most qK queries, the ITSR adversary at most qs
    T6BCost.lean             -- a graded cost judgement; the calls of key generation and signing: `cost_xmssRoot_top`, `cost_sign`
    T6BQueriesPrf.lean       -- the PRF adversaries for SK.seed and SK.prf: q1 distinct inputs; q_sib sibling inputs and qs or 2^32 qs candidates
  ROM/                       -- below the ROM line
    -- generic lemmas about probabilistic computations and the random oracle
    ProbLemmas.lean          -- lemmas about `ProbComp` that mention no handler: union bounds, events after a draw, expectations
    Collision.lean           -- the random oracle with owners; collisions at honest points: `prEvent_honestCollision_le`; potentials: `Credit`, `Credit.prEvent_le`, `Credit.or`
    Presample.lean           -- sampling the random oracle in advance
    Target.lean              -- fresh samples that hit targets designated after a first phase: `prEvent_bind_targetHit_le`; the potential of a fresh hit charged at the points of a class: `credit_freshHit`
    Oblivious.lean           -- oblivious honest storage: the hop for a secret part of a point
    CoverageLemma.lean       -- coverage of a fresh answer by an adaptively built history that keeps some honest answers: `prEvent_keptHit_le`, and `prEvent_coveredHit_le` for a history that keeps all
    CoveragePairs.lean       -- a fresh answer that hits an older entry of the log: `prEvent_pairHit_le`; its potential: `credit_pair`
    JointPotential.lean      -- a fresh hit charged at the points of a class, with a pair hit, on one budget: `prEvent_freshHit_or_pairHit_le`
    Stopped.lean             -- a handler stopped at a state predicate: `stopAt`; observations that are fixed from a stopping state on: `map_run_stopAt_evalDistEq`
    -- the experiment
    Bridge.lean              -- `Hashes` from oracle handlers; `Natural` under handlers, tables and caches; cache consistency; the transcript; `zeroOut`
    Instrumented.lean        -- the experiment with owners and honest phases: projection, accounting, consistency
    Collisions.lean          -- joint tweak of F, H and T; the node of an answer (`nodeTag`); provenance of the honestly sampled points
    DirectRun.lean           -- `honestStructure`; the run `directRun`, its prefix `directPrefix` up to the end of the phase before the adversary and its suffix `directSuffix`; `PrefixFacts`; `tableOf`; the facts on the run that the event bounds use
    CollisionBound.lean      -- R5 on the run; DIRECT-COLL: the collision classes of F, H and T, in both key modes
    Direct.lean              -- `ResidualWin`; the extraction theorem on the run
    -- the residual events
    Exhaustion.lean          -- PROB2 in the ROM: exhausted counter searches; the residual event `searchExhausted`
    Digit.lean               -- the digit-hash target: the residual event `digitCollision`
    Sibling.lean             -- the preimage of a derived sibling: the residual event `siblingPreimage`; the forged point with its address: `Sibling.siblingHit_of_residualWin`
    SecretsSplit.lean        -- `secretsHonest` on the run: `CoveredWin` (B3) or `UnrevealedWin` (R2); `CoverageBound`
    -- the key hops
    KeyClasses.lean          -- the classes of the keys K and SK.prf and of the payload SK.seed (`seedClass`, over `Bonsai.secretCall`)
    KeyHops.lean             -- the key hops G−1 to G2 on the run of the direct finish; `directRunQ`
    -- the hidden-input events (RB-R2)
    HiddenQueries.lean       -- the hidden-input events as logged queries: `HiddenChainQueried`, `UnrevealedSecretQueried`
    Labels.lean              -- labels of cells, the merged cache, conflicts
    LabelGames.lean          -- the faithful, masked and deferred label games; random oracle to faithful to masked
    Deferred.lean            -- the masked game is the deferred game and a fill; a conflict has probability at most q/2^160
    LabelCells.lean          -- the experiment over cell operations; its run in the faithful game
    Disclosure.lean          -- hidden cells are not named in the masked game
    HiddenBound.lean         -- RB-R2: `hiddenChainBound`, `unrevealedQueryBound` and the joint bounds
    -- FORS coverage (RB-B3)
    CoverageIdeal.lean       -- the ideal average of CoverageLemma for uniform tags is the average of NUM2, with live positions: `avgCov₂_le_of_live`
    CoverageCalls.lean       -- a cache that settles `sign` holds the randomizer, I and D points of counter 0
    CoverageSide.lean        -- the invariant of the signing oracle on the log of the run (custody)
    CoverageBound.lean       -- B3 for custody keys: `coverageBound_custody`; the events of a run other than a guessed randomizer: `Coverage.prEvent_body_rest_le`
    CoverageRegularSearch.lean -- PROB1 in the ROM: one randomizer search against prepared randomizers
    CoverageRegularInv.lean    -- the invariant of the signing oracle of a regular key; live pairs
    CoverageRegularGuess.lean  -- a prepared randomizer is accepted: the bound over all signing queries; the budget of the digest queries: `Coverage.expected_guessCount_le`
    CoverageRegularBound.lean  -- B3 for regular keys: `coverageBound_regular`
    -- the leakage statement
    LeakageCount.lean        -- LEAK, PROB1 for the leaked count: the accepted digest is independent of the number of rejected randomizers
    -- the assembly
    Assembly.lean            -- DIRECT: `win_cases`, `bound_of_coverage`, `custodyBound`, `regularBound`
    -- the shared-budget finish (proof-shared-budget.md)
    SharedBudget.lean        -- one target per point (`Shared.jointTarget`); the target hits on one budget, with the guessed randomizers of a custody key: `prEvent_targetWin_le`, `prEvent_targetWin_or_guess_le`
    SharedRegular.lean       -- regular keys: the accepted randomizers charged at the digest points, on the budget of the target hits: `prEvent_targetWin_or_badAt_le`
    SharedAssembly.lean      -- the assembly with the query keyed by SK.prf on a budget of its own: `sharedBound_custody`, `sharedBound_regular`, `custodyBoundShared`, `regularBoundShared`
    PrfCost.lean             -- the cost of a query log for SK.prf (`prfCost`) and its expectation: `tsum_prfCost_directRunL_le`
    SharedPrf.lean           -- the query keyed by SK.prf on the budget of the target hits and the randomizers, by stopping the run: `prEvent_targetWin_or_guess_or_prf_le`, `prEvent_targetWin_or_badAt_or_prf_le`
    SharedPrfAssembly.lean   -- the assembly with the query keyed by SK.prf on the shared budget: `prfBound_custody`, `prfBound_regular`, `custodyBoundPrf`, `regularBoundPrf`
    -- planned, header only
    B1.lean                  -- planned, header only: B1 (compositional finish)
    B2.lean                  -- planned, header only: B2 (compositional finish)
    B4.lean                  -- planned, header only: B4 (compositional finish)
    B5.lean                  -- planned, header only: B5 (compositional finish)
    T6B.lean                 -- T6-B in the form `Surface.Statements.StandardModel`: `standardModel`
    T7B.lean                 -- the standard-model experiment is `Surface.Games.experiment` under a table: `experiment_eq_simulateQ`; T7-B is deferred
    B6C.lean                 -- B6-C, the stretch goal (stretch-b6.md)
    -- B6-C, the stretch goal (stretch-b6.md)
    B6CBlocks.lean           -- blocks determine the message: `LEWord`, `block_congr`, `eq_of_blocks_eq`
    B6CDigit.lean            -- the first blocks of G: `digitBlocks`, `length_digitBlocks`, `digitPrefix_mem`; the birthday bound and the loss of G: `prEvent_digitCollision_le`
    B6CBlake2.lean           -- the composition with `F` is BLAKE2: `hashWith_F`, `hashes_compression_F` (imports Surface.Compression)
    B6CRoles.lean            -- the roles as compressions: `hashWith_prefix`, `F_compression`, `H_compression`, `G_compression`, `T_compression`, `F_final_inj`, `H_final_inj`, `G_final_inj`, `digitQuery_mem` (imports Surface.Compression)
    B6CTransfer.lean         -- the transfer: `Simulation`, `boundC_of_simulation`, the losses `lossC`, `custody_eta_lossC_le`, `regular_eta_lossC_le`, `custodyBoundC_of_simulation`, `regularBoundC_of_simulation`
    B6CSim.lean              -- the simulator over one table of randomness (`tapeSpec`): `decodeFinal`, `stepS`, `stepB`, `simImpl`, `simAdversary`; the cost relation `simAdversary_queryBound`; the loss of the presampled values `prEvent_firstBlocks_collision_le`; the bound `Simulates`; `custodyBoundC_of_simulates`, `regularBoundC_of_simulates`
    B6CDecode.lean           -- the decoder reads back key and message: `decodeFinal_sound`, `decodeFinal_complete`, `blocks_inj`; `pointB`, `keyMsg`; `initState_injOn`
    B6CUniform.lean          -- uniform views of chaining values: `wordsOf_bytes_evalDistEq`, `completeS_evalDistEq`
    B6CGames.lean            -- the experiment of the proof `xExp` and its handlers: `implR` (compression experiment), `progI` (simulated adversary), `progL`, `progE` (lazy and eager games), `fill`, `viewR`, the bad event `Bad`, the weights `wtX`
    B6CCouple.lean           -- the exact steps: `run_progL_proj`, `intertwines_fill`, `prEvent_progE_eq_progI`, `prEvent_progE_or_le`
    B6CInv.lean              -- the invariant `InvE` of the eager game, `invE_init`, `preservesInv_bad`; the domination `DomE` as a statement
    B6CInvE.lean             -- the eager game keeps its invariant: `preservesInv_invE`
    B6CDomS.lean             -- the domination at uniform sampling and BLAKE2s: `domE_unif`, `domE_honS`, `domE_advS`
    B6CDomH.lean             -- the domination at an honest BLAKE2b hash: `domE_honB`
    B6CDomB.lean             -- the domination at an adversary's BLAKE2b compression: `domE_advB`
    B6CBad.lean              -- the bad event of the eager game: `badBound`
    B6CCount.lean            -- the compressions of key generation and of a signing query: `keyGen_charge`, `sign_charge`, `keyGen_good`, `sign_good`, `verify_good`
    B6CCharge.lean           -- the budget of the experiment: `xExp_charge`, `xExp_good`
    B6CEndR.lean             -- the compression end: `advantage_eq_implR`
    B6CEndI.lean             -- the ideal end: `advantage_eq_progI`
    B6CMain.lean             -- the assembly from the parts: `prEvent_run_implR_le`, `simulates_of`
    B6CBudget.lean           -- the parts `chargeBound`, `endI`
    B6CFinal.lean            -- the simulation bound `simulates`; `custodyBoundC`, `regularBoundC`
  Numerics/                  -- certified evaluation
    Num1.lean                -- NUM1: the size of the slice (53, 8, 232) and the acceptance probability of WOTS+C
    Num2.lean                -- NUM2: the coverage average of FORS, for custody and regular keys; the check at the parameters of [R3.1]
    Num3.lean                -- NUM3: the exhaustion constants of PROB2; the arithmetic of the constants of the direct finish, of the coverage bound of regular keys and of the two assemblies of the shared-budget finish
    Num3C.lean               -- NUM3 for the compositional finish: the classical constants of the terms of T6-B and their sum
  Audit.lean                 -- #release: release theorems with the check of review-guide.md (CI, check 2); #roadmap_report
  Vectors.lean               -- root of the executable vectors: writes vectors/kat.json; --check compares (CI)
  TraceDump.lean             -- root of the executable tracedump: every hash call of keyGen and sign, for A4 (address-uniqueness.md)
  Refinement/                -- separate Lake package: requires BonsaiFV by path and the Aeneas library (Refinement/README.md)
    extract.sh               -- regenerates Extracted/ from src/ with Charon and Aeneas; --check for CI
    Extracted/               -- the generated Lean model of the verifier, of the honest signer (sign::sign_honest) and of key generation (sign::key_gen)
      FunsExternal.lean      -- hand-written: the boundary src/primitive.rs (BLAKE2 and the wipe of a secret), defined by Surface/Blake2.lean
    Refinement/              -- the statements, the conversions and the proofs, one file per Rust module
      Bytes.lean             -- conversions between Aeneas and Surface byte types
      Values.lean            -- node, u32, positionOf, modeOf, seedsOf, secretKeyOf, secretOf: Rust values as values of Surface/Spec
      Statement.lean         -- the statement VerifyRefines, with no proof
      SignerStatement.lean   -- the statements CounterRefines, DigitSumRefines, SignedNodeRefines, SignRefines, SignEncodes, KeyBuildRefines, KeyGenRefines, SignerRefines and LeafChunksRefine, with no proof
      Convert.lean           -- relations of positions and hashes; lemmas about Surface/Spec
      Hash.lean  Wots.lean  Fors.lean   -- one lemma per extracted function of src/hash.rs, src/wots.rs, src/fors.rs
      Verify.lean            -- src/verify.rs and the theorem verify_refines
      Popcount.lean          -- the steps of wots::count_ones count the set bits
      Search.lean            -- the signer's counter search of src/wots.rs; counter_refines (OTS2) and digit_sum_refines
      SignWots.lean          -- src/sign.rs: the chains and the public key of a one-time key
      Tree.lean              -- src/sign.rs: leaves, levels, derived siblings and the root of a tree
      SignFors.lean          -- src/sign.rs: the streamed FORS tree and the FORS public key
      SignedNode.lean        -- signed_node_refines (OTS1)
      SignBytes.lean         -- src/sign.rs: the bytes of a one-time signature
      Paths.lean             -- the paths of the specification's trees node by node; write_path
      Randomizer.lean        -- src/sign.rs: the randomizer search and findRandomizer
      SignLayers.lean        -- src/sign.rs: the loop of sign_found over the three layers
      Sign.lean              -- src/sign.rs: sign_found, sign_message, sign_honest; sign_refines (RB-SIGN step 3)
      Encode.lean            -- a byte string that decodes to a signature is its encoding; sign_encodes
      KeyBuild.lean          -- src/sign.rs: with_seeds, prepare_top; key_build_refines
      LeafChunks.lean        -- src/sign.rs: fill_leaves on the chunks of the threads; leaf_chunks_refine
      KeyGen.lean            -- src/sign.rs: derive_secrets, key_gen; key_gen_refines and signer_refines
      Audit.lean             -- #refinement_release: the release check of the ten theorems and the no-axiom check (review-guide.md, CI)
```

Lake libraries:

- `BonsaiSpec`: `Surface/Spec` and `Surface/Blake2.lean`. It imports only Std and is executable. A reviewer compares it with `docs/spec.md`.
- `BonsaiProofs`: everything else except `Vectors.lean` and `TraceDump.lean`. It imports Mathlib and VCVio.
- The executable `vectors`, with root `Vectors.lean`. It imports `Surface.Spec.Concrete`. `vectors --out FILE` writes `vectors/kat.json`, and `vectors --check FILE` regenerates it and compares the result byte for byte; CI runs the check ([where the checks run](review-guide.md#ci)).
- The executable `tracedump`, with root `TraceDump.lean`. It imports `Surface.Spec.Concrete`, runs `keyGen` and `sign` at BLAKE2 under `Hashes.logging` and prints every hash call, for the address check A4 ([address uniqueness](address-uniqueness.md#the-comparison-of-a4)). Its helpers `signAt` and `emitting` live in the file, outside `Surface/`. CI builds it and runs the regular tests of A4 ([where the checks run](review-guide.md#ci)).

All files are plain Lean files, not `module` files. A `module` file cannot import a plain one, and the proofs import the plain specification. A plain file that imports Mathlib, which is built as modules, gets a warning unless its library sets `allowNonModules = true`, and `--wfail` turns the warning into an error. `BonsaiProofs` sets it.

The specification is written once, generic in the hash. As in [PR7], the hash functions are a structure `Hashes (m : Type → Type)`:

- With `m = Id` and `Surface/Blake2.lean`, the specification runs and produces vectors.
- With `m` the oracle computation of `Surface/Oracle.lean`, the same definitions are the security experiment.

The specification's functions take the hashes as an argument, as in `Surface.Spec.verify H pk M sig`. `Surface.Spec.Concrete` fixes them to BLAKE2. Its functions are the ones that the vectors and the refinement theorem use.

**The files of the specification.** `Surface/Spec` has one file for each component of the scheme. A definition lives with its component, whichever of key generation, signing and verification calls it. All files share the namespace `Surface.Spec`.

- **Computations that name no hash.** `Counter.lean` has the counter search, and `Merkle.lean` the three tree computations. Their callers pass the hashes as arguments: the randomizer and the one-time counter are both `smallestCounter`, and FORS and XMSS both build their trees with `subtree` or `prunedSubtree` and recover a root with `rootFromPath`.
- **Components.** `Wots.lean`, `Fors.lean` and `Xmss.lean` each hold, in this order, the hashes of the component with their addresses, what the signer computes, and what the verifier recomputes. `Fors.lean` and `Xmss.lean` also define their part of a signature (`ForsProof`, `XmssSig`). The signing function of a component and its verification function are in one file: `otsSign` and `otsPublicKeyFromSig`, `forsSign` and `forsPublicKeyFromSig`, `xmssSign` and `xmssRootFromSig`. A reviewer sees there what the two share: the leaf, parent and public-key hashes, the chains, and the conditions on the digit hash.
- **Keys and pruning.** `Keys.lean` has `Seeds` and `SecretKey`, which the components take as arguments. `Pruning.lean` has the arithmetic of a regular key: the live positions and the built height. It imports no hash.
- **Bytes.** `Signature.lean` has `Signature` and the encoding and decoding of all parts of a signature and of a public key: spec section 7 in one file.
- **Operations.** `KeyGen.lean`, `Sign.lean` and `Verify.lean` compose the components, and each imports the components it names; none of the three imports another. `Verify.lean` holds only `verifySignature` and `verify`. It is the file that a reviewer compares with the Rust verifier and that `verify_refines` is about, and its docstring names the function and the file of each step of spec section 6.

The imports, with each file after the files it imports:

```
Bytes → Params → Address → Hash → Digest
Counter (no import)   Keys (Hash)   Merkle (Bytes)   Pruning (Address)
Wots (Counter, Keys)   Fors (Digest, Keys, Merkle)
Xmss (Merkle, Pruning, Wots)
Signature (Fors, Xmss)
KeyGen (Keys, Xmss)   Sign (Counter, Digest, Fors, Pruning, Signature, Xmss)   Verify (Digest, Fors, Signature, Xmss)
Trace (Verify)   Concrete (KeyGen, Sign, Trace)
```

`signDetail` and `verifySignature` write the three layers out, one line for each layer, and do not share a loop. The fields of a layer have a type that depends on the layer, `XmssSig (height layer)`, and the two bodies read line for line against step 3 of spec section 5 and step 4 of spec section 6. `otsPublicKeyFromSig` tests the digit hash with `qualifies` itself and does not call the signer's `otsAttempt`, so that the verifier's text shows G and the test as the specification and the Rust verifier do.

**Assumptions in one file.** `Surface/Assumptions.lean` lists everything that the release statements on security assume: the two models (A-ROM in `Surface/Oracle.lean`, the ideal compression functions in `Surface/Compression.lean`), the two premises (the adversary's resources `Adversary.QueryBound` in `Surface/Games.lean`, and the signing budget), and the two properties that `Games.experiment` has by construction (the signer is `Spec.sign`, with its smallest counters; one key with a uniform public seed). Each row names the file that states the assumption and the way it enters a statement. The definitions stay where they are used: the oracle declaration with the oracles, the cost model with the experiment. The file defines only `signingBudget`, the one quantity of the list that is not part of another definition.

- The signing budget is the plain premise `qs ≤ signingBudget mode` of `Statements.Bound`, `Statements.LowerOrder` and `Compression.BoundC`. There is no structure of signer hypotheses: it would have one field, and a reviewer of a statement would have to open it to read an inequality.
- The smallest-counter rule and the per-key seed are not premises, because they are not conditions on $q$ or $q_s$. They are properties of the program that answers signing queries and of the way the key is drawn. A premise for them would need an experiment with an arbitrary signer or with several keys; the experiment with the specification's signer and one key is the smaller definition to review, and `Assumptions.lean` says what a deployment owes for it.
- `signingBudget` is not in `Surface/Spec/Params.lean`: no function of the specification reads it, and the specification states it as a condition on the use of a key (spec section 5).

**The security parameter.** `Surface.Statements.securityBits` is `8 * nodeBytes`, and the statement forms use `2 ^ securityBits`. It is defined with the statements and not with the parameters of the specification, because no function of the specification reads it. Proofs use its value through `ROM.securityBits_eq`.

**Examples in `Surface/Oracle.lean`.** The file ends with the namespace `Oracle.Demo`: two oracle programs, a handler that answers from a fixed function, and three `example`s proven by `rfl` that show a call of the specification as one query and the results of the programs under the handler. They illustrate the docstring's account of VCVio, and no definition or statement uses them. They are the only proofs in `Surface/`.

**Statements first.** Each release theorem is a `def` in `Surface/Statements.lean`, and the proof file proves `theorem custody_release : Statements.CustodyBound := …`. A reviewer reads the claim without opening a proof, and the claim cannot drift when the proof changes. `verify_refines` is the exception: its statement mentions the extracted Rust code, so it is the `def` `Refinement.VerifyRefines` in `Refinement/Refinement/Statement.lean` ([refinement with Aeneas](rust-refinement.md#refinement-with-aeneas)).

**Axiom policy.**

- `BonsaiProofs` contains no `axiom`.
- No file contains `sorry`. An open statement is a hypothesis ([roadblocks.md](roadblocks.md#mechanism)).
- `Refinement/` contains no `axiom`, which `Refinement/Refinement/Audit.lean` checks. Aeneas leaves the boundary `src/primitive.rs` opaque, and `Refinement/Extracted/FunsExternal.lean` defines its functions by `Surface/Blake2.lean` and, for the wipe of a secret, as the zero array. These definitions are the trusted statement that the Rust boundary computes them.
