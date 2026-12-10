# Lemma stack

Part of the [formal verification plan](../PLAN.md). Read with: the proof file that uses the lemma.

## Encodings and one-time use (Bonsai, no probability)

| ID | Statement | Feeds |
| --- | --- | --- |
| ENC1 | The 22-byte address encoding is injective on valid (layer, tree, type, a, b, c). | O1, D4 |
| ENC2 | In the single-key game, the oracle points ([the random-oracle declaration](assumptions.md#the-random-oracle-declaration)) of distinct honest calls are distinct, except for one case: the digit hash evaluates many counters under one address. Each counter is a different point. Across roles, the input lengths or the leading bytes differ. Proven form (`Bonsai.Enc`): the decoder `decode S` reads back every call of the key with public seed S (`decode_point`); `Call.point` is injective on the calls of one key, with no condition on S (`point_injOn_ofSeed`); across keys it is injective except on T calls whose public seed equals the message label, whose point is that of an I call (`T_point_eq_I`), the overlap described in spec section 3. In the single-key game that overlap needs S equal to the message label: probability $2^{-160}$ for uniform S, counted in $\eta$. | R1, R5 |
| ENC3 | Block facts: the padded seed is one nonfinal block; address plus two nodes is 62 ≤ 64 bytes; the D input is exactly 128 bytes; the cached seed-block state equals the one-shot hash. | refinement, B6-C |
| ENC4 | F, H, $T_{\mathit{len}}$, $T_k$ and G form a collection when the tweak is (role, address), and every honest call within one key uses a distinct tweak. Proven form (`Bonsai.Collection`): under one public seed the call of a query determines the query (`Query.call_injective`), which with ENC2 gives distinct points for distinct tweaks or payloads; the members are the collection on their queries (`memberF_eval` to `memberG_eval`); a tweak of G is not a tweak of F (`tweak_G_ne_F`), although the address of a digit hash is the address of step 0 of chain 0 (`digitHash_eq_chainStep`); the chain-step addresses and the digit-hash addresses of the one-time keys are pairwise distinct (`chainStep_injective`, `digitHash_injective`). One call per tweak for the honest calls of F, H and T is `Bonsai.HonestCall.eq_of_tweak_eq` (R5); the digit hash has many counters under one tweak, which is why its notion is S-TCR(Prop). | D4, RB-T8 |
| OTS1 | The node that the one-time key at (layer, tree, leaf) signs depends only on the key and the position: the FORS public key, or the root of the tree below. | D2, RB-SIGN |
| OTS2 | With the smallest-counter search, each one-time key releases one digit set, and each digit-hash address releases one counter. | D2, D14, RB-SIGN |

## Extraction (no probability)

| ID | Statement | Origin |
| --- | --- | --- |
| L1 | For an encoding with the antichain property, distinct messages give a strictly smaller digit somewhere. Bonsai instance: distinct vectors with sum 232 are incomparable. | [BLINCS] `wotsC_antichain`, generalized to (53, 8, 232) |
| L2 | Chain composition. | [BDGHMS23] |
| CHAIN | A forged value at step $a^* < a$ that reaches the honest end either collides under F at some step, or equals the honest value at step $a^*$. | [HK22], Figure 4 of [Notes] |
| L3 | Two Merkle paths with the same index and root: the leaves are equal, or H collides on the path. | [BLINCS] `merkle_same_root_imp_eq_or_coll`, plus addresses |
| L3P | A forged path through a pruned region collides under H above the derived sibling, or produces the derived sibling's value under H at that sibling's own address. In the direct finish, the second case has probability at most $q/2^{160}$ (`ROM.prEvent_residualWin_siblingPreimage_le`). | new |
| L4 | Hypertree composition by induction over the list of layer heights. | [BLINCS] `hypertree_3layer_cut`, generalized |
| L5 | FORS extraction: a $T_k$ collision, an H collision, an F collision at a leaf, a forged secret equal to an unopened honest secret, or all indices already opened. | [BLINCS] `fors_forest_cut`, plus addresses |

## Reductions (standard model, compositional finish)

T1, T2, T8, L6, L7, T6 and T6-B, as in [compositional finish (optional)](proof-compositional.md).

| ID | Statement | Lean | Status |
| --- | --- | --- | --- |
| T1 | A signature of another message that recovers the public key of one WOTS-TW instance reaches the honest signature value in a chain with a smaller digit, or collides with the honest chain at a later step. | `Roadmap.Wots.forgery_cases` | proven |
| T2 | $d$ instances of WOTS-TW with uniform secrets: advantage at most $w - 2$ SM-UD advantages, one SM-TCR and one SM-PRE advantage of the chain function as a member of the collection. | `Roadmap.Wots.Scheme.advantage_le` | proven |
| T8 | $d$ instances of WOTS+C: advantage at most one S-TCR(Prop) advantage of the digit hash plus the advantage against $d$ instances of WOTS-TW. | `Roadmap.Wots.Counter.advantage_le`; at Bonsai with T2, `Bonsai.Collection.wotsC_advantage_le` | proven |
| L7 | T-openPRE at most SM-DSPR plus three times SM-TCR. | `Roadmap.L7.openPreAdvantage_le` | proven |
| L6 | SM-PRE at most SM-DSPR plus three times SM-TCR. | `Roadmap.L6.preAdvantage_le` | proven |
| T6, T6-B | The game sequence with the reductions of every hop: the advantage is at most the sum of the advantages of explicit adversaries against the notions, plus the exhaustion term. | `Bonsai.T6B.advantage_le`, with `advantage_le_game2` (the key hops), `advantage_le_eventsW` (the split) and the eight bounds of the events; `ROM.T6B.standardModel` | proven for Bonsai; the parametric T6 of `Roadmap/T6.lean` is not written |

The count lemmas of `Roadmap.Counts` are not yet connected to the reductions: the notions have no cap on the number of targets, and the number of challenge queries of each reduction is not stated.

## Probability lemmas (Bonsai)

| ID | Statement | Origin |
| --- | --- | --- |
| PROB1 | Rejection sampling. The first qualifying element of an i.i.d. uniform sequence is uniform on the qualifying set and independent of the number of rejections. This covers the regular randomizer, the WOTS+C counters, and the leakage statement in [side channels](side-channels.md). FORS coverage for regular keys uses another form, proven in the ROM: the search of the signer ends in a given set of prepared randomizers with bounded probability, from a state that the adversary prepared (`ROM.Coverage.prEvent_search_le`). The leakage statement uses a third form, proven in the ROM for the randomizer search of a regular key from every state of the oracle: on the event that the search accepts at a randomizer with no cached live digest, the accepted digest is uniform on the $2^{503}$ live digests and independent of the number of rejections and of the accepted randomizer (`ROM.Leakage.prEvent_search_digest`; `prEvent_findRandomizer_count_fresh` from a state without live digests, with no exception). The independence of the number of rejections and the accepted randomizer is not proven, and does not hold from every state ([side channels](side-channels.md#prob1-for-the-leaked-count)). | [PR7] `SignerGrinding`, generalized |
| PROB2 | Exhausted searches: a search whose $2^{32}$ points are fixed in advance and fresh fails with probability $(1 - p)^{2^{32}}$ (`ROM.prEvent_allFail_le_of_fresh`; `Bonsai.Prob.prEvent_forall_uniformSample` for independent draws). Proven form: the node that a one-time key signs is not fixed in advance, so the bound is a union over all path positions ($2^{32} \cdot 3$ one-time keys) and all $2^{160}$ possible signed nodes, $2^{194} \cdot (1 - p)^{2^{32}} \le 2^{-1496310}$. It bounds the residual event `searchExhausted` in both key modes (`ROM.prEvent_residualWin_searchExhausted_le`) and a custody signing query answered with `none` (`ROM.prEvent_signed_none_le_of_custody`) ([hypotheses on signers and game semantics](assumptions.md#hypotheses-on-signers-and-game-semantics)). The randomizer search of a regular key as a sequential search is not proven. | new |
| PROB3 | ITSR-live: a regular signer reveals FORS secrets only at the $2^{23}$ live positions; a forgery at a non-live position has no revealed secrets. Proven in the form that coverage uses: only the live digests of the signing oracle enter the history (`ROM.prEvent_keptHit_le`), and their ideal average is that of NUM2 with $2^{23}$ live positions (`ROM.Coverage.avgCov₂_le_of_live`). | [PR7] `IndependentViews`, `Coverage` |
| PROB4 | WOTS+C acceptance: $p = \tfrac12 \lvert S_{53,8,232} \rvert / 8^{53}$, with $\lvert S \rvert$ computed exactly. Proven: a uniform digit hash qualifies with probability exactly $\lvert S_{53,8,232} \rvert / 2^{160}$ (`Bonsai.Prob.prEvent_qualifies`). | [BLINCS] `wotsSliceCard`, generalized to base 8 |
| PROB5 | Two-stage digest: coverage for $D \circ I$ is at most coverage for a random function with 212 output bits (`Bonsai.prEvent_digestSig_eq`), plus $q \cdot q_s/2^{512}$ (a fresh first-stage digest of the signing oracle equals the first-stage input of an older query of the adversary to D) and $(q + q_s)^2/2^{513}$ (two first-stage digests collide, the points of I of the signing oracle included). Proven for custody keys, as two events of `ROM.coverageBound_custody` (`ROM.prEvent_pairHit_le`). For regular keys the two events cost $3(q + 2^{32} q_s)^2/2^{513}$, since a signing query tries up to $2^{32}$ candidates (`ROM.coverageBound_regular`). | new |
| PROB6 | Game-hop and union-bound algebra. | [BLINCS] `StandardModel`, VCVio |

## Below the ROM line

| ID | Statement |
| --- | --- |
| R1 | Each oracle point (primitive, key, exact bytes) decodes to at most one (role, address, payload). |
| R2 | Hidden freshness (RB-R2). Proven for the direct finish in both key modes: a query for a hidden chain value or for an unrevealed FORS secret has probability at most $q/2^{160} + q/2^{320} + 2^{-1496310}$ (`ROM.prEvent_hiddenQueried_le`; [the hidden-input events](proof-direct.md#the-hidden-input-events)). |
| R3 | First hit with history-dependent bounds: $\Pr[\text{some hit}] \le \sum_i \mathbb{E}\left[\Pr[\text{hit}_i \mid \text{history}]\right]$ (RB-R3). Proven for the events of one experiment with a potential: the probability of an event is at most the expectation of its final potential, and potentials add (`ROM.Credit.prEvent_le`, `ROM.Credit.or`; [potentials add](proof-shared-budget.md#potentials-add)). Proven for an event whose probability is bounded in another experiment, the query keyed by SK.prf: a potential of a handler is a potential of the handler stopped at a state predicate (`ROM.Credit.stopAt`), the charged samples of the stopped run are entries of the query log, and the expected cost of the query log is at most $q \cdot \varepsilon$ for $\varepsilon \ge 2^{-160}$ in both key modes (`ROM.tsum_prfCost_directRunL_le`; [the query keyed by SK.prf](proof-shared-budget.md#the-query-keyed-by-skprf)). |
| R4 | Per-query hit bounds: $2 \cdot 2^{-160}$ at points with a hidden honest input, $2^{-160}$ elsewhere, and the coverage bound in expectation for queries to D. Proven: $2^{-160}$ at every point for the target hits together, since a point has at most one target (`ROM.Shared.prEvent_jointHit_le`, `ROM.prEvent_targetWin_le`), and for the guessed randomizers of a custody key on the same budget (`ROM.prEvent_targetWin_or_guess_le`); $1/(2^{160} - (q + 2^{32}))$ for the target hits and the accepted randomizers of a regular key (`ROM.prEvent_targetWin_or_badAt_le`). A query keyed by SK.prf is on the same budget in both key modes, with $q/2^{320}$ more for a query keyed by K (`ROM.prEvent_targetWin_or_guess_or_prf_le`, `ROM.prEvent_targetWin_or_badAt_or_prf_le`). The second $2^{-160}$ of a hidden input and the covered digests are bounded on budgets of their own ([what stays additive](proof-shared-budget.md#what-stays-additive)). |
| R5 | In the single-key game, each relevant query maps to at most one honest target (from ENC2, OTS1, OTS2 and the single-seed hypothesis). |
| B3 | Coverage in Bonsai's adaptive game is bounded by the average of NUM2 ([FORS coverage](proof-coverage.md)). Proven for custody keys (`ROM.coverageBound_custody`), with the bound $q/2^{163} + (q/2^{160} + q/2^{320}) + q/2^{160} + q \cdot q_s/2^{512} + (q + q_s)^2/2^{513}$, which is $\tfrac{17}{8} \cdot q/2^{160}$ plus lower-order terms. Proven for regular keys (`ROM.coverageBound_regular`), with the bound $\tfrac{45}{16} \cdot q/2^{160} + q/2^{320} + 3(q + 2^{32} q_s)^2/2^{513}$. |
| B1, B2, B4, B5 | Generic bounds for the compositional finish: SM-TCR and S-TCR(+C), $(q+1)/2^n$ under DIST; key search; SM-UD; SM-PRE ($2(q+1)/2^n$) and multi-target SM-DSPR, all classical. |
| B6-C | Stretch: each role, composed from ideal BLAKE2 compressions, is a random oracle up to the loss of [the B6 stretch goal](stretch-b6.md). |

## Concrete bounds

| ID | Statement | Origin |
| --- | --- | --- |
| NUM1 | Exact WOTS+C acceptance probability, $\lvert S_{53,8,232} \rvert / 2^{160}$, and the expected trials per layer: $4140.62 < 1/p < 4140.63$. | new |
| NUM2 | In the ideal signing experiment, the expected fraction of digests covered by revealed secrets is at most $2^{-160}$ at $2^{21}$ signatures (regular, with live positions) and at $2^{28}$ (custody). Method: $X^{18}/2^{180}$ per position, factorial moments, Poisson comparison ([FORS coverage](proof-coverage.md)). Certified values: $2^{-163.48}$ (custody) and $2^{-162.70}$ (regular). | [PR7] `Statement.lean`, ported |
| NUM3 | The constants $c$, $c_0$ and $\eta$ of each finish, for both modes. Proven (`Numerics.Num3`): the exhaustion constants $(1 - p)^{2^{32}} \le 2^{-N}$ with $N = 1496504$ for a one-time counter search and $(1 - 2^{-9})^{2^{32}} \le 2^{-N'}$ with $N' = 12098499$ for the randomizer search of a regular key, and the contribution $2^{-1496310}$ of the exhausted searches to $\eta$ (`ROM.prEvent_residualWin_searchExhausted_le`). For the direct finish, proven with no hypothesis, with $c_0 = 0$ and `Statements.LowerOrder` (`ROM/Assembly.lean`; `custody_release` and `regular_release` in `Audit.lean`): $c = \tfrac{41}{8} + 2/2^{160}$ and $\eta = 2 \cdot 2^{-1496310} + q \cdot q_s/2^{512} + (q + q_s)^2/2^{513}$ for custody keys, $c = \tfrac{109}{16} + 2/2^{160}$ and $\eta = 2 \cdot 2^{-1496310} + 3(q + 2^{32} q_s)^2/2^{513}$ for regular keys. For the proven part of the shared-budget finish, with the same $c_0$ and $\eta$ and the query keyed by SK.prf on the shared budget (`ROM.custodyBoundPrf` and `ROM.regularBoundPrf` in `ROM/SharedPrfAssembly.lean`; `custody_release_shared_prf` and `regular_release_shared_prf` in `Audit.lean`): $c = \tfrac{17}{8} + 2/2^{160}$ for custody keys and $c = \tfrac{45}{16} + 2/2^{160}$ for regular keys, with the arithmetic `Numerics.Num3.prf_custody_linear_eq`, `prf_regular_linear_eq`, `fortyFive_sixteenths`, `guess_le` (the constant $\tfrac{25}{16}$ of the first class of a regular key), `one_le_mul_div_of_le` and `one_le_coe_mul_div`. With that query on a budget of its own (`ROM.custodyBoundShared` and `ROM.regularBoundShared` in `ROM/SharedAssembly.lean`; `custody_release_shared` and `regular_release_shared` in `Audit.lean`): $c = \tfrac{25}{8} + 2/2^{160}$ for custody keys and $c = \tfrac{59}{16} + 2/2^{160}$ for regular keys, with the arithmetic `Numerics.Num3.shared_custody_linear_eq`, `shared_regular_linear_eq`, `fiftyNine_sixteenths` and `div_le_mul_div_23`, a case of `div_le_mul_div_of_le`. For the compositional finish, the arithmetic only (`Numerics.Num3C`): with the classical generic constant of each term, $c = \tfrac{153}{8} + 2^{-160}$ (custody) and $c = \tfrac{81}{4} + 2^{-160}$ (regular), $c_0 = 1$, $4.25 < \log_2 c < 4.26$ and $4.33 < \log_2 c < 4.34$ (`custody_bits`, `regular_bits`); the generic bounds are not proven. | new |

## Functional theorems

These cover the specification's functions and need no cryptographic assumptions. Their identifier is FUNC.

- Completeness in both modes: `sign sk m = some σ → verify pk m σ = true`. `Bonsai.Functional` proves it for every `H : Hashes Id`, with `.run`, as decoded fields (`sign_complete`) and as bytes (`verify_sign`). The release form `Surface.Statements.Completeness` is proven in `Audit.lean`: `Surface/Statements.lean` imports the oracle declaration, which `Bonsai/` may not import ([CI](review-guide.md#ci), check 4).
- Signing is deterministic.
- The verifier does not depend on the key mode.
- Sizes and layout:
  - $7812 = 20 + 18 \cdot 220 + 3 \cdot 1064 + 32 \cdot 20$;
  - the offset table of spec section 7;
  - $139 = 53 \cdot 7 - 232$ chain steps per layer.
- Pruning: `J &&& 0xFE008080 = 0` holds exactly when the leaf is in the live slice at every layer, and $2^{23}$ positions are live.
