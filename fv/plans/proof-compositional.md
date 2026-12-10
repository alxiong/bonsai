# Compositional finish (optional)

Part of the [formal verification plan](../PLAN.md). Read with: [proof-direct.md](proof-direct.md), [assumptions.md](assumptions.md), `fv/sphincs-roadmap.typ`.

T6-B is T6 with the departures of [Bonsai departures](review-guide.md#bonsai-departures). Its statement is the sum of the right-hand column of the table in [the game sequence](proof-direct.md#the-game-sequence), as a per-adversary inequality in the standard model: for every hash family $H$ and every forger $\mathcal A$, explicit adversaries $\mathcal B_i = R_i(\mathcal A)$ satisfy $\mathrm{Adv}_H(\mathcal A) \le \sum_i \mathrm{Adv}_{i,H}(\mathcal B_i) + \Pr[\text{exhaustion}]$, with the challenge queries of each $\mathcal B_i$ bounded by its count. T6-B is proven in this form (`Bonsai.T6B.advantage_le`), and the targets of every adversary against a notion with targets are at most its count ([target counts](#target-counts)). The adversaries must be explicit: for a fixed hash family, an adversary that is only claimed to exist can have advantage 1.

T7-B (compositional) substitutes a generic bound for each term:

| Term | Generic bound | Classical status |
| --- | --- | --- |
| A-PRF-* | B2, key search | routine |
| A-ITSR | B3, with [FORS coverage](proof-coverage.md) | as in the direct finish |
| A-UD-F | B4 | classical bound from lazy sampling (RB-B4) |
| A-TCR-*, A-STCR-G | B1 | routine |
| A-PRE-F, A-PREU-H | B5, PRE part | routine classically: $2(q+1)/2^n$ for the image of a uniform input |
| A-FORS-SK | B5, DSPR part, plus B1 | classical multi-target DSPR bound (RB-B5) |

With all terms at their classical values, $c = \tfrac{153}{8} + 2^{-160}$, about $2^{4.26}$, for custody keys and $c = \tfrac{81}{4} + 2^{-160}$, about $2^{4.34}$, for regular keys, with $c_0 = 1$ (`Numerics.Num3C`). This is arithmetic on the constants of B1 to B5 as the sources give them; the bounds are not proven. The estimate $2^{4.5}$ of the notes counts $w$ SM-UD terms where T2 has $w - 2$.

## What is proven

Every statement is in the standard model, for an arbitrary hash family, and has the axioms `propext`, `Classical.choice` and `Quot.sound` (`Audit.lean`).

| Part | Statement | Lean |
| --- | --- | --- |
| Notions | D4 to D14 as experiments and advantages, and the rows of [assumptions.md](assumptions.md#the-notions-for-bonsai) | `Surface/Notions.lean` |
| ENC4, RB-T8 | Bonsai's collection with the tweak (role, address); WOTS-TW and WOTS+C at Bonsai satisfy the conditions of T2 and T8 | `Bonsai.Collection.wots_lawful`, `wotsC_lawful` |
| T1 | the extraction for one WOTS-TW instance | `Roadmap.Wots.forgery_cases` |
| T2 | $d$ instances of WOTS-TW with uniform secrets | `Roadmap.Wots.Scheme.advantage_le` |
| T8 | $d$ instances of WOTS+C | `Roadmap.Wots.Counter.advantage_le` |
| T8 and T2 at Bonsai | the advantage against $d$ instances of Bonsai's WOTS+C is at most A-STCR-G, six times A-UD-F, A-TCR-F and A-PRE-F, for explicit adversaries | `Bonsai.Collection.wotsC_advantage_le` |
| L7, L6 | T-openPRE, and SM-PRE, from SM-DSPR and three times SM-TCR | `Roadmap.L7.openPreAdvantage_le`, `Roadmap.L6.preAdvantage_le` |
| The experiment | EU-CMA for a fixed hash family; it is the experiment of `Surface/Games.lean` with the hash oracles answered by a table | `Bonsai.T6B.experiment`, `ROM.T7B.experiment_eq_simulateQ` |
| G−1 → G2 | the advantage is at most A-PRF-K, A-PRF-SEED and the PRF advantage for SK.prf, plus the probability of `game2` | `Bonsai.T6B.advantage_le_game2` |
| G2, presampled | `game3` has the distribution of `game2`, with the secrets and the derived siblings sampled before the adversary runs | `Bonsai.T6B.game2_evalDistEq` |
| The split | a win of `game3` is one of nine events; with a full WOTS+C forgery as the one-time signature event and one exhaustion term, `Bonsai.T6B.prEvent_game3_le_exhausted` | `Bonsai.T6B.advantage_le_events`, `advantage_le_eventsW` |
| The eight reductions | each event but the exhausted search is bounded by the advantage of an explicit adversary against its notion ([the reductions](#the-reductions)) | `prEvent_covered_le`, `prEvent_treeColl_le`, `prEvent_sibling_le`, `prEvent_rootsColl_le`, `prEvent_otsKeyColl_le`, `prEvent_leafColl_le`, `prEvent_wotsForge_le`, `prEvent_unrevealed_le'` |
| **T6-B** | for every hash family, key mode and adversary, the advantage is at most `Bonsai.T6B.bound` | `Bonsai.T6B.advantage_le`; as `Surface.Statements.StandardModel`: `ROM.T6B.standardModel`, `t6b_custody` and `t6b_regular` in `Audit.lean` |
| Target counts | the targets of each adversary against a notion with targets are at most its count of Table 2; the PRF adversary for K makes at most $q_K = 2$ function queries and the ITSR adversary at most $q_s$ ITSR queries; the PRF adversary for SK.seed asks only at $q_1$ secrets of the hypertree, and the one for SK.prf only at $q_{\text{sib}}$ derived siblings and at most $q_s$ (custody) or $2^{32} q_s$ (regular) randomizer candidates | [target counts](#target-counts) |
| The constant | the sum of the classical constants of the terms, $c = \tfrac{153}{8} + 2^{-160}$ (custody) and $c = \tfrac{81}{4} + 2^{-160}$ (regular), with $c_0 = 1$; about 155.74 and 155.66 bits | `Numerics.Num3C`, arithmetic only |

### The WOTS part

`Roadmap.Wots.Scheme` is WOTS-TW over a collection: the chain function F as a member, the tweak of every chain step of every instance, and the digits of a message, with the property of L1 as a hypothesis (`Scheme.Lawful`). The game of D2 (`Scheme.game`) has a first stage without the public parameter, with a signing oracle (a fresh instance key with uniform secrets for each query) and the collection oracle, and a second stage that receives the public parameter and names a signing query, a message and a signature. A run is valid if the signed instances are pairwise distinct and no collection query has the tweak of a chain step of a signed instance.

- **Hybrids.** Hybrid $k$ computes a chain with digit $b$ from a uniform value planted at step $\min(k, b - 1)$. Hybrid 0 is the game, and in hybrid $w - 2$ every signature value with a positive digit is F of a uniform value. The SM-UD adversary `udRed k` plants a challenge at step $k$ of the chains with $b \ge k + 2$ and walks the later steps through the collection oracle; it runs hybrid $k$ in the real world and hybrid $k + 1$ in the ideal world (`prEvent_smUd_udRed`).
- **The last hybrid.** `tcrRed` makes the chain values from the digit on targets of SM-TCR, and `preRed` makes the signature value a target of SM-PRE. A win shows a collision or a preimage by `forgery_cases`; both adversaries search for it among their targets and the chain values of the forged signature (`tcrFind`, `preFind`).
- **T8.** `Counter` is the WOTS+C layer: the digit hash as a member, the predicate, the code word of a digest and the order of the counters. A forgery whose digest has the code word of the honest digest is a collision at a target of S-TCR(Prop) (`stcrRed`); otherwise it is a forgery of WOTS-TW for the code word (`wotsRed`, which searches the counter through the collection oracle).

### The key hops

`Bonsai/T6B.lean` writes the experiment with the hash family of the honest signer as a parameter, separate from the hash family of the adversary's queries and of the final verification. Each PRF adversary runs the experiment with one class of the signer's hashes routed to the function oracle: `redK` routes BLAKE2b keyed by 40 bytes, `redSeed` routes the calls of F at addresses of type 5 or 6, and `redPrf` routes BLAKE2b keyed by 20 bytes. `Bonsai.Sim` turns each routed family into a change of secret. In `game2` the one-time and FORS secrets are values of a lazily sampled random function of the public seed and the address, and the randomizer candidates and the derived siblings are values of a lazily sampled random function of the input bytes.

### The split

`Bonsai/T6BGame3.lean` defines `game3`: the public seed, the secrets as a uniform function `sec` of the address and the derived siblings as a uniform function `sib` of the sibling address are sampled first, and the randomizer candidates stay lazily sampled. On its support, the public root is the root of the deterministic hash family `hk H S sec sib` with the seeds `seeds0 mode S` (`game3_support`), every signing answer is `sign` of an explicit hash family (`game3_signed`), and a win shows an event of the extraction against `hk` (`game3_event`). `Bonsai/T6BSplit.lean` names the nine events on the outcome; each includes the win:

| Event | Extraction event | Hop | Notion that bounds it |
| --- | --- | --- | --- |
| `CoveredEv` | all FORS secrets honest, and the digest covered by the logged digests | G2 → G3 | `itsrAdvantage` |
| `TreeCollEv` | a collision of H at an honest tree or FORS node | G3 → G3.1 | `tcrAdvantage` for `memberH` |
| `SiblingEv` | the preimage of a derived sibling | G3 → G3.1 | `preUAdvantage` for `memberH` |
| `RootsCollEv` | a collision of T at a FORS public key | G3.1 → G3.2 | `tcrAdvantage` for `memberT 18` |
| `OtsKeyCollEv` | a collision of T at a one-time public key | G3.2 → G3.3 | `tcrAdvantage` for `memberT 53` |
| `LeafCollEv` | a collision of F at a FORS leaf | G3.3 → G3.4 | `tcrAdvantage` for `memberF` |
| `WotsForgeEv` | at a layer whose leaf, and the leaves above it, are in the built slice: the honest search succeeds, the forged node differs from the honest signed node, the forged digit hash qualifies and the forged chain ends are the honest ones (`Bonsai.WotsForgery`) | G3.4 → G4 | `(wotsC H).advantage`, then `Bonsai.Collection.wotsC_advantage_le` |
| `UnrevealedEv` | all FORS secrets honest, and one not revealed | G4 | `openPreAdvantage` for `memberF`, then L7 |
| `ExhaustedEv`, inside `AnyExhaustedEv` | an honest counter search on the path is exhausted; some one-time key at a leaf of a built slice has an exhausted search | — | none: the term `Bonsai.T6B.exhaustion` |

The first split (`Bonsai/T6BSplit.lean`) has the event `WotsEv`: a collision of F in a chain, a digit-hash collision or a hidden chain value. It does not give a win of the WOTS+C game, which asks for another node than the signed one and for all the chain ends: the extraction produces these events also for the honest node with another counter. `Bonsai/ExtractionW.lean` redoes the extraction of one layer with the case split on the signed node, without L1 and CHAIN, which are inside T8 and T2, and `Bonsai/T6BSplitW.lean` has the split with `WotsForgeEv`.

### The reductions

Each adversary has a first stage without the public seed and a second stage that runs the adversary as `game3` does.

| Event | Adversary | First stage | Files |
| --- | --- | --- | --- |
| `CoveredEv` | `redItsr` | no stages: it answers a signing query with the randomizer of its ITSR oracle, kept by message, and the rest of `sign` | `Bonsai/T6BItsr.lean` |
| `TreeCollEv`, `RootsCollEv`, `OtsKeyCollEv`, `LeafCollEv` | `redTreeColl`, `redRootsColl`, `redOtsKeyColl`, `redLeafColl`, all `plantRed` of a member | the honest structure of all positions with a placeholder seed, each call read back from its bytes: a call of the member is a challenge, asked once, and every other call of F, G, H or T a collection query | `Bonsai/SeedSim.lean`, `StageRun.lean`, `T6BPlant.lean`, `T6BColl.lean` |
| `SiblingEv` | `redSibling` | a uniform target at each derived sibling of a built tree (`sibAddrs mode`: $q_{\text{sib}}$ addresses for a regular key, none for a custody key); the targets are the first 20 bytes of the table of derived siblings | `Bonsai/T6BSib.lean` |
| `WotsForgeEv` | `redWots` | three passes over the one-time keys of the hypertree, layer 0 first: the signing oracle of the WOTS+C game at each key, for the node that the key signs, with H, T and the FORS leaves through the collection oracle | `Bonsai/T6BWots*.lean` |
| `UnrevealedEv` | `redOpen` | a challenge at every FORS leaf address; the second stage signs in two passes and opens the eighteen targets of a digest only when signing succeeds | `Bonsai/T6BFors*.lean` |

`Bonsai.SeedSim` is the congruence of the honest computations across two public seeds. The reduction to the WOTS+C game is exact on the keys without an exhausted counter search, because the signing oracle of the game gives no public key when its search fails; this is why the bound has the exhaustion term `Bonsai.T6B.exhaustion H mode`, the probability over the public seed and the tables that some one-time key at a leaf of a built slice has an exhausted search. It does not depend on the adversary (`prEvent_anyExhausted`).

### Target counts

In every outcome of its first stage, each adversary of the bound against a notion with targets asks at most as many targets as its count of Table 2 at Bonsai's parameters ([review-guide.md](review-guide.md#target-counts)), in both key modes. The statements are in `Bonsai.T6B.Counts`.

| Term | Adversary | Count | Lean |
| --- | --- | --- | --- |
| A-TCR-H, A-TCR-T18, A-TCR-T53, A-TCR-F at the FORS leaves | `redTreeColl`, `redRootsColl`, `redOtsKeyColl`, `redLeafColl` | $q_4$, $q_5$, $q_6$, $q_7$ | `length_targets_treeColl_run` and its three companions |
| A-FORS-SK (T-openPRE) | `redOpen` | $q_8$ | `length_targets_open_run` |
| A-PREU-H | `redSibling` | $q_{\text{sib}} = 7 + 2^9 + 2^{16}$; none for a custody key | `length_targets_sibling_run` |
| the game of WOTS+C | `redWots` | $q_G$ instances | `length_signed_wots_run` |
| A-STCR-G | `stcrRed` of `redWots` | $q_G$ | `length_targets_stcr_run` |
| A-UD-F, A-PRE-F | `udRed k` and `preRed` of `wotsRed` of `redWots` | $q_2$ | `length_targets_ud_run`, `length_targets_pre_run` |
| A-TCR-F in the chains | `tcrRed` of `wotsRed` of `redWots` | $q_3$ | `length_targets_tcr_run` |

- **The one-time keys.** The first stage of `redWots` asks the signing oracle at the keys of the hypertree only (`Counts.InHypertree`: the tree below $2^{24}$, $2^{16}$ or 1 by layer and the leaf below $2^{\text{height}}$), each at most once through its memo, so it makes at most $q_G = 2^{32} + 2^{24} + 2^{16}$ signing queries on every path (`isQueryBoundP_redWots`). The forgeries that the extraction produces are at positions of a path, which are keys of the hypertree, and signing reads the chain ends of keys only, so the reduction is exact as before. For a regular key the passes also ask the keys outside the built slices. The honest structure of a regular key reads only the keys whose leaf and the leaves above it are in the built slices, $2^{23} + 2^{16} + 2^9$ of them; the count $q_G$ of Table 2 holds without that restriction, in both modes.
- **T8 and T2** (`Roadmap/WotsCounts.lean`). `stcrRed` answers a signing query with one challenge of S-TCR(Prop), `wotsRed` with at most one signing query of WOTS-TW, `udRed k` and `preRed` with at most one challenge per chain, and `tcrRed` with at most $\mathit{steps} = 7$ challenges per chain. A first stage with at most $d$ signing queries on every path (VCVio's `IsQueryBoundP`) gives at most $d$, $d$, $53 d$, $53 d$ and $53 \cdot 7 \cdot d$ challenge queries, and each challenge oracle records one target per query (`length_le_of_isQueryBoundP`).
- **The derived siblings.** A preimage of a derived sibling is at the sibling of a tree whose leaves in the layers above are in the live slice: the residual event `siblingPreimage` keeps that liveness. These addresses (`IsSibAddr`, `sibSet`) are the seven siblings of the top tree and one in each of the $2^9$ built trees of layer 1 and the $2^{16}$ built trees of layer 0. For a custody key the first stage asks no target, so the term A-PREU-H is 0 (`Bonsai.T6B.preUAdvantage_sibling_custody`); the bound keeps it for both modes.

**Query counts.** Uniform sampling is not counted.

| Adversary | Queries | Count | Lean |
| --- | --- | --- | --- |
| `redK` | function queries of A-PRF-K | $q_K = 2$: the derivations of SK.seed and SK.prf | `Bonsai.T6B.isQueryBoundP_redK` |
| `redItsr` | ITSR queries | $q_s$ for an adversary with at most $q_s$ signing queries: one randomizer per message, kept | `Bonsai.T6B.isQueryBoundP_redItsr`; for `Surface.Games.Adversary.QueryBound`, `ROM.T6B.isQueryBoundP_redItsr` |
| `redSeed` | function queries of A-PRF-SEED | at most $q_1$ distinct inputs: the public seed and a secret of the hypertree | `Bonsai.T6B.Queries.allQueriesSatisfy_seedRun`, `card_secretSet_le`; `allQueriesSatisfy_redSeed` |
| `redPrf` | function queries of the PRF of SK.prf | at most $q_{\text{sib}}$ distinct inputs of derived siblings (none for a custody key), and for an adversary with at most $q_s$ signing queries at most $q_s$ (custody) or $2^{32} q_s$ (regular) other queries, counted with repetition, each a randomizer candidate | `Bonsai.T6B.Queries.allQueriesSatisfy_prfRun`, `isQueryBoundP_prfRun`; `allQueriesSatisfy_redPrf`, `isQueryBoundP_redPrf`; for `Surface.Games.Adversary.QueryBound`, `ROM.T6B.isQueryBoundP_redPrf` |

- The ITSR game of the standard model has no oracle for D: `redItsr` evaluates D itself. These evaluations are not queries of the notion and are not counted.
- **The cost of the signer** (`Bonsai/T6BCost.lean`). `Cost m` is a graded judgement on the computations of a monad: a cost and a postcondition, closed under `pure`, `bind` and weakening, and lifted through `StateT` and `WriterT`. `Calls` says that a hash family costs 0 at every call of the honest signer: F at a chain step, a FORS leaf, a secret of a key of the hypertree (`Counts.InHypertree`) or a FORS secret of a position of layer 0 (`IsHtSecret`); G, H, T, I and D; for a regular key, a derived sibling at an address of `IsSibAddr`; and at most $r$ at a randomizer. Under it the root of the top tree costs 0 and `sign` at most $r$ times the number of candidates: 1 for a custody key, which accepts every position, and $2^{32}$, the fuel of the search, for a regular key (`cost_sign`). Signing reads only the positions of the path of an accepted position, so the siblings that it derives are those of built trees. The run of an adversary with at most $q_s$ signing queries costs at most $q_s$ times the cost of a signature (`Bonsai/T6BQueriesPrf.lean`, `cost_forge`, `cost_seedsGame`).
- **SK.seed.** The function queries of `redSeed` are the signer's derivations of one-time and FORS secrets at the public seed. In a run with the public seed $S$ every function query is at $(S, A)$ with $A$ in `secretSet`, the 53 secrets of each key of the hypertree and the FORS secrets of the $2^{32}$ positions of layer 0: $q_1$ addresses (VCVio's `AllQueriesSatisfy`). Key generation and every signing query recompute the secrets of the trees they read, so the number of queries counted with repetition grows with the number of signing queries; it is not stated.
- **SK.prf.** The function queries of `redPrf` are the randomizer candidates and the derived siblings. In a run with the public seed $S$ every function query is the input of a derived sibling at an address of `sibAddrs mode` ($q_{\text{sib}}$ addresses for a regular key, none for a custody key) or of a randomizer candidate. The candidates are at most one per signing query for a custody key, and at most $2^{32}$ for a regular key (about 512 in expectation). So a run asks at most $q_{\text{sib}} + 2^{32} q_s$ distinct inputs for a regular key and $q_s$ for a custody key. The derived siblings are recomputed by key generation and by every signing query; their number with repetition is not stated.

## What remains

**Query counts.** The function queries of `redSeed` and the sibling queries of `redPrf` are bounded by their distinct inputs, not counted with repetition ([target counts](#target-counts)). A PRF adversary that keeps the answers of its function oracle and asks each input once has the same advantage and at most $q_1$, respectively $q_{\text{sib}} + 2^{32} q_s$, function queries; it is not defined in Lean.

**T7-B is deferred.** Classically it would restate the direct finish with a worse constant: about 155.7 bits ($c \approx 19.1$ and $20.3$, `Numerics.Num3C`) against the 158.91 and 158.51 bits of the proven shared-budget finish. T6-B is the part with lasting value: it has the shape of the literature, and a quantum statement takes the generic bounds as hypotheses. B1, B2, B4 and B5 are not started. They cannot be stated against the notions as they are: each notion of `Surface/Notions.lean` is an experiment for one fixed hash family `H : Hashes Id` and evaluates `H` as a function, so no query count bounds a second stage. A generic bound needs either the notions and the reductions written over a hash oracle, or a probability measure on hash families (an infinite product over the countable type `Point`) with a transfer from the lazily sampled oracle of `Surface/Games.lean`; both change `Surface/Notions.lean`, and the first is recorded as an option in [open-items.md](open-items.md). `ROM.T7B.experiment_eq_simulateQ` relates the experiments for one table. B4 and the multi-target DSPR of B5 have no proven classical constant in the sources (RB-B4, RB-B5).
