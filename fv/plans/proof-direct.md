# Game sequence and direct finish

Part of the [formal verification plan](../PLAN.md). Read with: [assumptions.md](assumptions.md), [proof-coverage.md](proof-coverage.md), [lemmas.md](lemmas.md).

## The game sequence

All finishes use the hops of T6 with the Bonsai hops inserted. For each hop, the table gives the event that loses the game. It also gives how that event is bounded in the direct finish and in the compositional finish.

| Hop | The game is lost if ... | Direct finish (ROM event) | Compositional finish |
| --- | --- | --- | --- |
| G−1 → G0 | SK.seed and SK.prf are no longer derived from K | a query keyed by K | A-PRF-K |
| G0 → G1 | secrets are no longer computed as F(A, SK.seed) | a query to F with input SK.seed | A-PRF-SEED |
| G1 → G2 | randomizers and derived siblings are uniform | a query keyed by SK.prf | A-PRF-MSG, A-PRF-SIB |
| G2 → G3 | the forgery's FORS part uses only revealed secrets | a query to D covered by revealed secrets ([FORS coverage](proof-coverage.md)) | A-ITSR |
| G3 → G3.1 | H collision in some tree (L3), or H output equal to a derived sibling (L3P) | an H query returning an honest node or sibling | A-TCR-H, A-PREU-H |
| G3.1 → G3.2 | $T_k$ collision in a FORS public key (L5 a) | a $T_k$ query returning an honest value | A-TCR-T18 |
| G3.2 → G3.3 | $T_{\mathit{len}}$ collision in a one-time public key (L4) | a $T_{\mathit{len}}$ query returning an honest value | A-TCR-T53 |
| G3.3 → G3.4 | F collision at a FORS leaf (L5 c) | an F query returning an honest leaf | A-TCR-F ($q_7$ part) |
| G3.4 → G4 | the forgery contains a WOTS+C forgery for one of fewer than $2^{33}$ instances | a digit-hash match, an F query returning an honest chain value, or a query for a hidden chain value (L1, CHAIN) | T8, then T2 |
| G4 | the forger reproduced an unrevealed FORS secret | a query for a hidden FORS secret, or one returning its leaf | L7: A-FORS-SK |

## Direct finish

The direct finish bounds each event of [the game sequence](#the-game-sequence) in the ROM against the full query budget, and adds the bounds. Every event is one of four kinds:

- **Collisions and second preimages at an honest point** (H, $T_k$, $T_{\mathit{len}}$, F at revealed values, the digit hash): at most $q/2^{160}$ per event class, where $q$ includes the verification of the output. For F, H and T, domain separation (R1, R5) makes each query relevant to at most one honest target. For the digit hash R5 does not hold: the honest signer evaluates many counters, so many honest points, under one address. The single target per address, the digit hash at the accepted counter, comes from the injectivity of the digit-hash address in the position together with OTS1 and OTS2. The classes of F, H and T share one bound $q/2^{160}$, proven for both key modes ([the collision classes of F, H and T](#the-collision-classes-of-f-h-and-t)); the digit hash is a class of its own, with the bound $q/2^{160}$ proven for both key modes (`ROM.prEvent_residualWin_digitCollision_le`).
- **Preimages of a value whose honest input is hidden:** chain values below the revealed digit, unopened FORS secrets, and the secrets behind SK.seed. The event of each class is a query of the adversary or of the final verification at the honest input itself; another preimage of the honest value is a collision of F and is counted there. The step needs hidden freshness (R2): conditioned on the adversary's view, the hidden input is still a fresh random value. It is proven for both key modes: the classes together, with the guess of SK.seed, cost $q/2^{160} + q/2^{320}$, and $2^{-1496310}$ for a counter search that is exhausted after the FORS secrets are read ([the hidden-input events](#the-hidden-input-events)).
- **Key guesses** (K, SK.seed, SK.prf): $q/2^{320}$ for K, and $q/2^{160} + q/2^{320}$ for SK.seed and for SK.prf, where the second summand is the loss of the hop for K. All three are proven for both key modes ([the key hops](#the-key-hops)).
- **FORS coverage:** [FORS coverage](proof-coverage.md).

The constant $c$ is the sum of the per-class constants. NUM3 computes it exactly, together with $c_0$ and $\eta$.

The direct finish needs neither T1, T2, L6 nor L7, nor the bounds B4 and B5. VCVio's SLH-DSA development proves a classical-ROM bound for a related scheme, and it is the reference for how these events are organized.

## Organization in Lean

The direct finish is organized around one experiment, one extraction step and one generic lemma per kind of event. The files are `ROM/Bridge.lean`, `ROM/Collision.lean`, `ROM/Presample.lean`, `ROM/Instrumented.lean`, `ROM/Pilot.lean`, `ROM/Collisions.lean`, `ROM/CollisionBound.lean`, `ROM/Direct.lean`, `ROM/Target.lean`, `ROM/Exhaustion.lean`, `ROM/Digit.lean`, `ROM/Sibling.lean`, `ROM/Oblivious.lean`, `ROM/KeyClasses.lean`, `ROM/KeyHops.lean`, `ROM/SecretsSplit.lean`, `ROM/HiddenQueries.lean`, `ROM/Labels.lean`, `ROM/LabelGames.lean`, `ROM/Deferred.lean`, `ROM/LabelCells.lean`, `ROM/Disclosure.lean` and `ROM/HiddenBound.lean`, with the deterministic statements in `Bonsai/Calls.lean`, `Bonsai/Classify.lean`, `Bonsai/SiblingCalls.lean`, `Bonsai/HonestTrace.lean`, `Bonsai/ForgedTrace.lean`, `Bonsai/EventSplit.lean`, `Bonsai/Prob.lean`, `Bonsai/Sim.lean`, `Bonsai/Revealed.lean`, `Bonsai/SecretCalls.lean`, `Bonsai/Cells.lean`, `Bonsai/CellsSim.lean` and `Bonsai/CellReads.lean` (with `ROM/CellsNatural.lean`).

### The instrumented experiment

`ROM.instrumented mode A pre post` is `Games.experiment` over hash queries that carry an owner (`ROM.Owner`: key generation, `pre`, signing oracle, adversary, final verification, `post`), returning the transcript. Two honest phases are parameters:

- `pre sk` runs after key generation and before the adversary;
- `post t` runs after the verification of the adversary's output (a completion phase).

It runs against `ROM.ownedRomImpl`, the random oracle `romImpl` with a ghost log: when a query samples a fresh answer, the point is logged with the owner of that query. The owner of a cache entry is the owner of the query that sampled it. Proven, for all `pre` and `post`:

- **Projection.** The transcript has the distribution of the transcript of `Games.experiment` (`instrumented_transcript_evalDistEq`), so the advantage is the probability that it wins (`advantage_eq_prEvent_instrumented`). This uses that a computation run in advance, with its result dropped, does not change the output distribution of what follows (`ROM.run'_bind_const_evalDistEq`).
- **Accounting.** From `Adversary.QueryBound A q qs`, at most `q` hash queries have a non-honest owner (`isQueryBoundP_instrumented`), and the signing log has at most `qs` entries (`signed_length_le_of_mem_support_instrumented`).
- **Consistency.** A win is a forgery of the deterministic specification under every table that agrees with the final cache (`forgery_of_wins_instrumented`).
- **Honest owners.** Every point cached at the end of `pre` has an honest owner in the final state (`exists_cache_of_natural_pre`).

### From a win to an event of the final state

For a winning run, fix a table $f$ that agrees with the final cache. `Bonsai.extraction_keyGen` under the hash functions of $f$ gives one event of `Bonsai.Event`. Each event is then restated on the final state (cache and log), where $f$ no longer appears, and bounded there. For a collision event `Bonsai.Collision` this takes three facts:

1. the point of the forged call is cached, because `verify` evaluates it (`ROM.verifyTrace_mem_cache` gives this for every evaluation of `verify`);
2. the point of the honest call is cached and was sampled by an honest owner;
3. the honestly sampled points of the role have one point per tweak (R5).

`ROM.hCollision_of_collision_of_pre` is this step for the H collisions, given 1 and that `pre` evaluates the honest call.

### Ownership is by sampling

The collision bound holds when "honest entry" means "sampled by an honest query". It fails when it means "read by an honest query": a non-honest part that queries $q$ points of one tweak, and an honest part that then reads one of two colliding ones, has one honest point per tweak and a collision with probability about $q^2/2^{160}$.

So the honest structure is computed in the phase `pre`, before the adversary runs: every honest call that does not depend on a message (all calls of the roles F, G, H and T, for every position) is then sampled by an honest owner. `ROM.honestStructure sk` is this computation in both key modes: `Bonsai.structureAt` at each of the $2^{32}$ positions, built from `forsSign`, `xmssTree`, `signedNode` and `otsCounter`. A completion phase `post` alone does not give fact 2: the adversary or the verification can sample the point of an honest call before the completion evaluates it, and that event would need its own bound. The calls that depend on a message (randomizer, I, D) are in no collision class.

### Generic lemmas by kind of event

| Kind | Generic lemma | Status | VCVio |
| --- | --- | --- | --- |
| Collision at an honest point, one honest point per tweak (H, $T_k$, $T_{\mathit{len}}$, F) | `ROM.prEvent_honestCollision_le`: $q \cdot \varepsilon$ for a tweak function on points and a tag function on answers with point probabilities at most $\varepsilon$; both orders of sampling; constant 1 | proven; applied to F, H and T together, in both key modes | `OracleComp.expected_credit_of_increments` (potential argument) |
| Hit of a designated target: a collision with several honest points per tweak (digit hash: one accepted counter among the rejected ones), or a preimage at a tweak with no honest point (derived sibling) | `ROM.prEvent_bind_targetHit_le`: targets designated, at most one per tweak, by the result and the state at the end of a first phase (in `directRun`, the experiment up to the end of `pre`); the non-honest samples of the second phase, at most $q$, hit them with probability at most $q \cdot \varepsilon$; one-directional, with no uniqueness hypothesis on the honest points; constant 1. The two-directional form (an honest target sampled after a non-honest point of its tweak) is not a union bound over single samples, and `directRun` does not need it | proven, by the expected-potential argument; applied to the digit hash (`ROM.prEvent_residualWin_digitCollision_le`) and to the derived siblings (`ROM.prEvent_residualWin_siblingPreimage_le`), in both key modes | `OracleComp.expected_credit_of_increments` (potential argument) |
| Key guess (K, SK.seed, SK.prf) | `ROM.prEvent_logImplQ_force_le_add` and `ROM.prEvent_secretQueried_logImplQ_force_eq` (`ROM/Oblivious.lean`): for a class of points with a secret part, the random oracle against the oblivious oracle, which stores the class points of honest queries in a side cache whatever their secret part; they agree until a non-honest query has the secret part $s$; `ROM.prEvent_bind_secretQueried_le`: loss $q \cdot \varepsilon$ for a secret that the oblivious run does not use | proven; applied to K, SK.seed and SK.prf in both key modes ([the key hops](#the-key-hops)) | `StateT/UntilBad.lean` (`QueryImpl.AgreeUntilBad`); the construction is that of `RandomOracle/HiddenSeed.lean`, with routing by owner in place of derivation queries |
| Preimage of a value with a hidden honest input (chain values below the digit, unopened FORS secrets) | honest values as lazily drawn labels of a graph; a query at the point of a node whose child is undrawn is a guess of a fresh label | proven, with constant 1 for both classes and SK.seed together (`ROM.prEvent_mask_conflict_le`, `ROM.prEvent_hiddenQueried_le`; [the hidden-input events](#the-hidden-input-events)) | `StateT/UntilBad.lean` (`QueryImpl.DominatedUntilBad`), `StateT/Measure.lean` (`QueryImpl.Intertwines`), `RandomOracle/Commute.lean`, `OracleComp.expected_credit_of_increments`; the games follow `RandomOracle/{Relabel,Defer}.lean` |
| FORS coverage | `ROM.prEvent_coveredHit_le` (`ROM/CoverageLemma.lean`): the tags of the class points sampled by honest queries are the history, and the tags of those sampled by non-honest queries are the candidates; for a monotone `covered` and tags of fresh answers with one law, a history of at most $n$ entries covers a candidate with probability at most $q$ times the coverage of the ideal experiment with $n$ independent tags. `ROM.prEvent_pairHit_le` (`ROM/CoveragePairs.lean`): a fresh answer hits an older linked entry, $\varepsilon$ per linked pair of the final log | proven; applied to custody keys (`ROM.coverageBound_custody`, [FORS coverage](proof-coverage.md#b3-in-lean-custody-keys)); regular keys use the form `ROM.prEvent_keptHit_le`, in which only the live digests enter the history (`ROM.coverageBound_regular`, [regular keys](proof-coverage.md#regular-keys)) | `OracleComp.expected_credit_of_increments`, `prEvent_le_tsum_prEvent_mul_cost`; `RandomOracle/ClassIndexedTape.lean` not used (no tape: the potential averages over the draws that are still to come) |

### The pilot: H collisions

`ROM/Pilot.lean` bounds the class "an H query returning an honest node" (hop G3 → G3.1). The tweak of a point is the public seed and address of the H call that evaluates it (`ROM.hTweak`, from `Bonsai.Enc.decode`), and the tag is the 20-byte answer. `ROM.HCollision S s` is the event on a final state `s`: an H call under `S` sampled by an honest owner and another H call under `S` at the same address are cached with the same answer.

- `prEvent_honestUnique_and_hCollision_le`: $\Pr[\text{uniqueness} \wedge \texttt{HCollision}] \le q/2^{160}$, with no hypothesis beyond `Adversary.QueryBound A q qs`.
- `prEvent_hCollision_le`: $\Pr[\texttt{HCollision}] \le q/2^{160}$ when uniqueness holds on every run.

### The collision classes of F, H and T

`ROM/CollisionBound.lean` bounds the six collision events of `Bonsai.Event` for the roles F, H and T together, in both key modes, with one application of `ROM.prEvent_honestCollision_le`:

- `ROM.CollisionWin z`: under some table that agrees with the final cache, the adversary's signature verifies and shows `Bonsai.CollisionEvent`, a collision between an honest call on the path of its position (`Bonsai.PathCall`) and a call that verification makes (`Bonsai.ForgedCall`).
- `ROM.prEvent_collisionWin_le` (DIRECT-COLL): for `Adversary.QueryBound A q qs`, $\Pr[\texttt{CollisionWin}] \le q/2^{160}$ in the experiment of either key mode with `pre := honestStructure` and no completion phase. The constant is 1 for the three roles together.

The proof has four parts:

- **Tweak.** `ROM.callTweak S` is the role and address of the call of F, H or T under the public seed `S` that evaluates a point (`Bonsai.Enc.decode S`). It depends on `S`, so the generic lemma is applied after the sampling of `K` and `S` (`ROM.prEvent_le_of_fhtCollision`). The tag is the 20-byte node, with `ROM.prEvent_first20_le` for the 64-byte answers of T.
- **R5** (`ROM.honestUnique_instrumented`, both key modes). Every point with an honest owner is an evaluation, under a table that agrees with the final cache, of key generation, of the honest structure or of `sign` (`ROM.honest_point_mem_trace`). Every such evaluation of role F, H or T is an honest call (`Bonsai.classified_keyGen`, `classified_sign`, `classified_structureOn`), and honest calls with one role and address are equal (`Bonsai.HonestCall.eq_of_tweak_eq`).
- **Honest calls** (`Bonsai.path_evaluated`, both key modes). `structureAt` evaluates every call of `PathCall`, so its point is cached at the end of `pre` and has an honest owner. `PathCall` names only calls that the key builds: a tree node of the built slice or a leftmost node above it (`slice`), and a one-time key at a leaf of the built slice (`live`). The extraction proves these conditions: L3P (`Bonsai.L3P.pruned_fold_cases`) places its collision at such a node, and `XmssEvent.treeCollision` records it. Without them the event is not one of the collision lemma: at a leaf outside the built slice of a regular key, `Bonsai.Honest.treeNode` is a node of the full tree, which no honest computation evaluates, and a table that agrees with the final cache is unconstrained at its point.
- **Forged calls** (`Bonsai.forged_evaluated`, both key modes). `verifySignature` evaluates every call of `ForgedCall` of a signature it accepts, so its point is in the final cache.

### The key hops

`ROM/Oblivious.lean`, `ROM/KeyClasses.lean` and `ROM/KeyHops.lean` prove the three key guesses on the run of the direct finish, in both key modes. `ROM.directRunQ mode A` is `directRun` with a log of the points of the hash queries with a non-honest owner (the adversary's and those of the final verification); dropping the log gives `directRun` (`ROM.map_directRunQ`).

- `ROM.prEvent_keyQueried_le`: a logged point is keyed by K with probability at most $q/2^{320}$ (hop G−1 → G0).
- `ROM.prEvent_seedQueried_le`: a logged point is a call of F under the public seed, at an address of type 5 or 6, with payload SK.seed with probability at most $q/2^{160} + q/2^{320}$ (hop G0 → G1).
- `ROM.prEvent_prfQueried_le`: a logged point is keyed by SK.prf with probability at most $q/2^{160} + q/2^{320}$ (hop G1 → G2).

**Technique: oblivious honest storage.** A class of points with a secret part (`ROM.SecretClass`) is given by the secret part of a point, a map that forgets it and a map that sets it. Three handlers answer the owner-tagged queries: the random oracle with a query log (`logImplQ`), the coupled oracle (`coupledImpl C s`), which stores the class points with secret part $s$ in a side cache at their canonical points, and the oblivious oracle (`oblImpl C`), which stores there the class points of *honest* queries whatever their secret part and sends every non-honest query to the main cache. The coupled oracle, merged, is the random oracle (`map_run_coupledImpl`). The coupled and the oblivious oracle agree until a non-honest query has the secret part $s$ (`agreeUntilBad_coupled_obl`, with VCVio's `QueryImpl.AgreeUntilBad`). The oblivious oracle does not use the secret, so for a secret with point probabilities at most $\varepsilon$ the query log holds it with probability at most $q \cdot \varepsilon$ (`prEvent_bind_secretQueried_le`).

The hop applies to a computation whose honest class queries all have the secret part $s$. This is a statement about the specification, not about the handler: `Bonsai/Sim.lean` proves that two hash families with two sets of secrets that agree on the secret derivations and on the public roles give the same key generation, honest structure and signatures (`Bonsai.Sim`, in every monad). With the naturality of the specification this turns "the honest queries with their secret part forced to $s$" into "the experiment with the secret $s$" (`ROM.simulateQ_force40_bodyH`, `ROM.exists_forceSeed_bodyH`, `ROM.exists_force20_bodyH`).

The three classes are the points of BLAKE2b with a 40-byte key, the points of F under the public seed at an address of type 5 or 6 (read off the input bytes with `Bonsai.Enc.decode`), and the points of BLAKE2b with a 20-byte key (`ROM/KeyClasses.lean`). K is uniform and independent of the oblivious run. SK.seed and SK.prf are the first 20 bytes of the two seed derivations, which in the oblivious run for K are fresh uniform answers in the side cache (`ROM.run_oblImpl_oblBody`); `ROM.prEvent_first20_le` bounds their point probabilities by $2^{-160}$, so the hops need no statement that `first20` of uniform bytes is uniform. `ROM.prEvent_directRunL_le_obl_add` is the hop for K as a transfer of an event to the oblivious run, with loss $q/2^{320}$.

The hops do not use VCVio's `SecretEncoding`, which takes a computation over derivation queries and starts from the empty cache. Here the honest queries stay queries at points and are routed by their owner, and the hops for SK.seed and SK.prf start from the cache that holds the parameter hash.

### The hidden-input events

`ROM/SecretsSplit.lean` and `ROM/HiddenQueries.lean` reduce the two residual kinds with a hidden honest input to two statements about the query log. `ROM/HiddenBound.lean` proves both, for both key modes.

- **Split of `secretsHonest`.** `Bonsai.Revealed Ds J t x` says that a signing history with digests `Ds` reveals the FORS secret at position `J`, tree `t` and leaf index `x`: some digest of the history has position `J` and index `x` at tree `t`. A digest is covered in the sense of `Numerics.Num2.Covered` exactly when its eighteen secrets are revealed (`Bonsai.covered_iff_revealed`). On the run, `ResidualWin .secretsHonest` gives `ROM.CoveredWin` (the digest of the output is covered by the digests of the answered signing queries, B3) or `ROM.UnrevealedWin` (some forged secret is an unrevealed honest secret, R2): `ROM.coveredWin_or_unrevealedWin`. `ROM.residual_secretsHonest_le` derives the bound of `secretsHonest` from `ROM.CoverageBound` and `ROM.UnrevealedBound`.
- **Queries.** The final verification evaluates the forged calls with a non-honest owner, so their points are in the query log of `directRunQ` (`ROM.verify_evaluated_mem_qlog`). Hence `ResidualWin .hiddenChainValue` implies `ROM.HiddenChainQueried`: the log holds the point of an honest chain step, on a one-time key on a path (`pathPos J ℓ`) with accepted honest digits $d$, at a step below $d_i$ (`ROM.hiddenChainQueried_of_residualWin`). The event names only one-time keys on paths: the honest values are read under the table that extends the final cache with zeros, and at a position on no path that table holds nothing of the honest structure. And `ROM.UnrevealedWin` implies `ROM.UnrevealedSecretQueried`: the log holds the point of the honest FORS-leaf call at an unrevealed leaf (`ROM.unrevealedSecretQueried_of_unrevealedWin`). `ROM.residual_hiddenChainValue_le` and `ROM.unrevealedBound_of_queryBound` derive the two pending bounds from `ROM.HiddenChainBound` and `ROM.UnrevealedQueryBound`.

**Cells.** `Bonsai/Cells.lean` writes the honest computations over cells addressed by name. `Bonsai.Cells m` has the reads `chainValue p i t`, `forsSecret p x` and `forsLeaf p x`; `Cells.xmssRoot`, `Cells.structureOn` and `Cells.sign` are the computations of key generation, the honest structure and signing with every use of SK.seed replaced by a read of a cell, and with the cells of the specification (`Cells.ofHashes H k`) they are the specification's computations (`Cells.xmssRoot_ofHashes`, `Cells.structureOn_ofHashes`, `Cells.sign_ofHashes`). In `Cells.ofHashes` a chain cell is F of the cell below it and a FORS leaf is F of its secret (`Cells.ofHashes_chainValue_succ`, `Cells.ofHashes_forsLeaf`): a hidden value enters the specification only as the payload of the call that computes the next cell. `Bonsai/CellReads.lean` proves which cells are read, with logging cells: key generation and the honest structure read a chain only at its end (`Bonsai.chainRead_xmssRoot`, `Bonsai.chainRead_structureOn`); signing reads a chain at its end or at the digit of `Honest.counter` at its position, also when a later counter search fails (`Bonsai.chainRead_sign`), and reads a FORS secret only at the eighteen opened indices at the position of the digest (`Bonsai.secretRead_sign`). The honest structure also reads, and drops, the FORS secrets at index 0 of each tree. `ROM/CellsNatural.lean` proves that the computations over cells commute with monad morphisms.

In both events the adversary queries the honest input itself. A second preimage of the honest value is a collision of F, counted in the collision classes. So the constant is 1, not 2.

**The label games.** A cell is named by the address of the call of F that computes it, and `ROM.par` gives its parent, the cell whose value is the payload of that call; a one-time secret and a FORS secret have no parent, and their payload is SK.seed (`ROM/Labels.lean`). The games answer the owner-tagged queries with a main cache and lazily drawn labels of cells. A *conflict* (`ROM.LabConflict`) is an entry of the main cache at a call of F with its honest payload. The hops run on the experiment after the seed derivations:

1. *Random oracle to faithful game.* A call of F with its honest payload is answered by the label of its address, every other query by the main cache. An event is at most the event on the merged cache, or a conflict (`ROM.prEvent_logImplQ_le_faith`).
2. *The experiment to cell operations.* In the faithful game the experiment runs as `ROM.labBody`, in which the honest parts touch and read cells by name: a chain read at step $t$ touches the cells below $t$ and reads the cell at $t$, and the honest structure only touches the FORS secrets (`ROM.simulateQ_faith_labBody`). `labBody` does not use SK.seed (`ROM.labBody_seed`).
3. *Faithful game to masked game.* A read names its cell, a touch does not, and a query of the adversary gets a label only if its payload is the label of a named parent. An event is at most the event, or a conflict (`ROM.prEvent_faith_le_mask`).
4. *Disclosure.* In the masked game no chain cell below the honest digit is named, and no FORS secret that the signing log does not reveal (`ROM.named_labBody`). So a logged query with a hidden honest payload is a conflict (`ROM.conflict_of_hidEvent`).
5. *Masked game to deferred game.* Touched cells are drawn after the run, by a fill. The distribution is the same (`ROM.intertwines_fill`, `ROM.prEvent_mask_eq_defer`).
6. *Potential.* In the deferred game a label is drawn after the guesses that the main cache holds against it. Each logged call of F is charged $2^{-160}$ once: when the parent of its address is drawn, or, at an address without parent, when SK.seed is drawn. A conflict has probability at most $q/2^{160}$ (`ROM.prEvent_mask_conflict_le`).

The hop for K adds $q/2^{320}$. The bounds, for both key modes:

- `ROM.hiddenChainBound`: `ROM.HiddenChainBound mode` with $q/2^{160} + q/2^{320}$.
- `ROM.unrevealedQueryBound`: `ROM.UnrevealedQueryBound mode` with $q/2^{160} + q/2^{320} + 2^{-1496310}$. Signing reads the FORS secrets before the counter searches of the layers, so an exhausted search reads secrets that no answer reveals; the last summand is the probability of such a search.
- `ROM.prEvent_hiddenQueried_le` and `ROM.prEvent_hiddenWin_le`: the two events together, and the two winning events together, with $q/2^{160} + q/2^{320} + 2^{-1496310}$.

### The assembly

`ROM/Direct.lean` reads a winning run under the table that extends its final cache with zeros. `Bonsai.extraction_keyGen` and `Bonsai.Event.collision_or_residual` give `CollisionWin` or a residual event of one of five kinds (`Bonsai.ResidualKind`: `digitCollision`, `searchExhausted`, `hiddenChainValue`, `secretsHonest`, `siblingPreimage`). `ROM.Pending mode b` is the hypothesis of the assembly: the bounds `b kind q qs` on $\Pr[\texttt{ResidualWin kind}]$. The collision classes are bounded by `ROM.prEvent_collisionWin_le` in both key modes. `ROM.direct_bound` (DIRECT) gives `Statements.Bound mode 1 0 η` with $\eta(q, q_s) = \sum_{\text{kind}} b(\text{kind}, q, q_s)$, and `ROM.direct_bound_linear` moves the multiples of $q/2^{160}$ in the pending bounds into the constant. In custody mode `siblingPreimage` has probability zero and needs no bound. The key guesses and the FORS coverage enter inside the bounds of `hiddenChainValue` and `secretsHonest`: `ROM.residual_hiddenChainValue_le` gives the field of `hiddenChainValue` from `ROM.HiddenChainBound`, and `ROM.residual_secretsHonest_le` gives the field of `secretsHonest` from `ROM.CoverageBound` and `ROM.UnrevealedBound` ([the hidden-input events](#the-hidden-input-events)).

`Pending.lean` instantiates the assembly. `ROM.OpenStatements` has one field per statement that is still open (`ROM.HiddenChainBound`, `ROM.UnrevealedQueryBound` and `ROM.CoverageBound`), `ROM.OpenStatements.pending` gives `ROM.Pending` at the bounds `ROM.openBound mode`, with the proven bounds of the digit-hash collision, of the exhausted search and of the preimage of a derived sibling, and `ROM.bound_of_openStatements` gives `Statements.Bound mode 2 0 η` with $\eta = 2^{-1496310} + b_{\text{chain}} + b_{\text{secret}} + b_{\text{cover}} + b_{\text{sibling}}$, where $b_{\text{sibling}}$ (`ROM.siblingBound`) is 0 for custody keys and $q/2^{160}$ for regular keys. The constant 2 is one unit for the collision classes of F, H and T and one for the digit hash. For regular keys, the release theorem needs, beyond the open statements, the constants of their bounds (NUM3) and `Statements.LowerOrder` for the resulting $\eta$.

For custody keys, `Pending.lean` has three further theorems, each with the hypotheses `ROM.HiddenChainBound .custody` and `ROM.UnrevealedQueryBound .custody`, which `ROM.hiddenChainBound` and `ROM.unrevealedQueryBound` prove:

- `ROM.custody_bound_of_hidden` gives `Statements.Bound .custody 2 0 η` with $\eta = 2^{-1496310} + b_{\text{chain}} + b_{\text{secret}} + b_{\text{cover}}$, where $b_{\text{cover}}$ is the proven bound of `ROM.coverageBound_custody`.
- `ROM.custodyBound_of_hidden` (NUM3) gives `Statements.CustodyBound c 0 η`, which includes `Statements.LowerOrder`. Its further hypotheses are $b_{\text{chain}} + b_{\text{secret}} \le c_H \cdot q/2^{160} + k_H \cdot q/2^{320} + \eta_H$, and $\eta_H \le 2^{-161}$ for $q \le 2^{160}$ and $q_s \le 2^{28}$. The constants are $c = \tfrac{33}{8} + c_H + (1 + k_H)/2^{160}$ and $\eta = 2^{-1496310} + q \cdot q_s/2^{512} + (q + q_s)^2/2^{513} + \eta_H$. In $c$, $\tfrac{33}{8}$ is 1 for the collision classes, 1 for the digit hash and $\tfrac{17}{8}$ for FORS coverage.
- `ROM.custodyBound_of_hidden_of_eq` is the same statement for an $\eta$ written out and any $c$ that is at least this value, the form that the release theorem applies.

The two proven bounds have this form with $c_H = 2$, $k_H = 2$ and $\eta_H = 2^{-1496310}$. The joint bound `ROM.prEvent_hiddenWin_le` has $c_H = 1$ and $k_H = 1$; it needs an assembly that takes the two winning events together.

### Statements still to prove

Of the residual kinds, `digitCollision`, `searchExhausted` and `siblingPreimage` are proven for both key modes: `ROM.prEvent_residualWin_digitCollision_le` gives $q/2^{160}$ (`ROM/Digit.lean`), `ROM.prEvent_residualWin_searchExhausted_le` gives $2^{-1496310}$ (`ROM/Exhaustion.lean`) and `ROM.prEvent_residualWin_siblingPreimage_le` gives $q/2^{160}$ (`ROM/Sibling.lean`). The key guesses are proven for both key modes. The kinds `hiddenChainValue` and `secretsHonest` are reduced to `ROM.HiddenChainBound` and `ROM.UnrevealedQueryBound`, proven for both key modes, and `ROM.CoverageBound`, proven for custody keys (`ROM.coverageBound_custody`) and for regular keys (`ROM.coverageBound_regular`).

Preimage of a derived sibling: proven, with constant 1. `ROM.prEvent_residualWin_siblingPreimage_le` (`ROM/Sibling.lean`) gives $q/2^{160}$ by the designated-target lemma. The tweak of an H point is its public seed and address, and the target at the address of a derived sibling is the value of that sibling. The targets are fixed at the end of the phase `pre`, which evaluates every derived sibling that the event can name (`Bonsai.derivedSibling_of_structureAt`). No honest computation evaluates H at such an address (`Bonsai.OffSibling`, with `offSibling_keyGen`, `offSibling_structureOn` and `offSibling_sign` in `Bonsai/SiblingCalls.lean`), so the forged call is a fresh non-honest sample that hits the target. The proof uses no key hop: the bound holds for an adversary that knows every sibling.

Key guesses: proven ([the key hops](#the-key-hops)).

Hidden inputs: proven, for both key modes ([the hidden-input events](#the-hidden-input-events)).

FORS coverage (RB-B3; proven for both key modes):

- The statement is `ROM.CoverageBound mode b`: the probability of `ROM.CoveredWin` on `directRun` is at most `b q qs`. `CoveredWin z` says that the adversary wins, every FORS secret of its signature is honest, and `Numerics.Num2.Covered` holds for the digest of its output against the digests of the answered signing queries (`ROM.runDigests`), all under the table of the final cache.
- Custody keys: `ROM.coverageBound_custody` proves `ROM.CoverageBound .custody ROM.Coverage.custodyCoverBound`, with the bound $q/2^{163} + (q/2^{160} + q/2^{320}) + q/2^{160} + q \cdot q_s/2^{512} + (q + q_s)^2/2^{513}$: the covered digests of the adversary, the query keyed by SK.prf, the guessed randomizers, the guessed first-stage digests and the collisions of the first stage ([B3 in Lean](proof-coverage.md#b3-in-lean-custody-keys)). The constant of the class is $17/8$ (`ROM.Coverage.custodyCoverBound_eq`). The term of SK.prf is the event of `ROM.prEvent_prfQueried_le`; an assembly that bounds this event once for all classes saves it here.
- Regular keys: `ROM.coverageBound_regular` proves `ROM.CoverageBound .regular ROM.Coverage.regularCoverBound`, with the bound $\tfrac{45}{16} \cdot q/2^{160} + q/2^{320} + 3(q + 2^{32} q_s)^2/2^{513}$. `ROM.coverageBound_regular_sharp` has $q/(2^{160} - (q + 2^{32}))$ for the guessed randomizers in place of $\tfrac{25}{16} \cdot q/2^{160}$ ([regular keys](proof-coverage.md#regular-keys)).
