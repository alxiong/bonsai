# Assumptions

Part of the [formal verification plan](../PLAN.md). Read with: [review-guide.md](review-guide.md) for the departures, [lemmas.md](lemmas.md) for ENC and OTS.

## The notions, for Bonsai

This is Table 1 of [Notes] instantiated for Bonsai, with the terms of [Bonsai departures](review-guide.md#bonsai-departures) added. The rows are definitions in `Surface/Notions.lean`, and they are the terms of T6-B (compositional finish). The direct finish uses only the oracle declaration ([the random-oracle declaration](#the-random-oracle-declaration)) and the hypotheses on signers ([hypotheses on signers and game semantics](#hypotheses-on-signers-and-game-semantics)). In it, each row names the class of ROM event that plays the same role.

| ID | Notion ([Notes] def.) | Bonsai function | Protects | Targets | Source |
| --- | --- | --- | --- | --- | --- |
| A-PRF-K | PRF (D9) | BLAKE2b-512 keyed by K, key label | SK.seed and SK.prf | $q_K$ | new |
| A-PRF-SEED | PRF, key in message position | F(A, SK.seed), types 5 and 6 | one-time and FORS secrets | $q_1$ | [HK22] |
| A-PRF-MSG | PRF | BLAKE2b-512 keyed by SK.prf, message label | randomizer candidates | $q_s \cdot$ candidates | [HK22] |
| A-PRF-SIB | PRF | BLAKE2b-512 keyed by SK.prf, derived-sibling label | derived siblings | $q_{\text{sib}}$ | new |
| A-ITSR | ITSR (D10) | bits [0, 212) of D(I(·)); MAP with $h = 32$, $k = 18$, $a = 10$ | FORS coverage | $q_s$ | [R3.1] |
| A-UD-F | SM-UD (D7), times $w$ | F at chain steps | unrevealed chain values | $q_2$ | [HK22] |
| A-TCR-F | SM-TCR (D5) | F at chain steps and FORS leaves | chain and leaf collisions | $q_3 + q_7$ | [HK22] |
| A-PRE-F | SM-PRE (D6) | F at chain positions | chain values at signature positions | $q_2$ | [HK22] |
| A-TCR-H | SM-TCR | H, FORS and XMSS parents | Merkle collisions | $q_4$ | [HK22] |
| A-TCR-T18 | SM-TCR | $T_k$ over 18 FORS roots | FORS public keys | $q_5$ | [HK22] |
| A-TCR-T53 | SM-TCR | $T_{\mathit{len}}$ over 53 chain ends | one-time public keys | $q_6$ | [HK22] |
| A-FORS-SK | 3 × SM-TCR + SM-DSPR (D8) | F at FORS leaves | unopened FORS secrets | $q_8$ | [HK22] eq. 12, [BHK+19] Claim 23 |
| A-STCR-G | S-TCR(+C) (D14) | digit hash G; Prop = leading bit zero and digit sum 232 | digit-set matches | $q_G$ | [SPX+C] |
| A-PREU-H | SM-PRE with uniform targets | H at parents of derived siblings | paths through pruned subtrees | $q_{\text{sib}}$ | new |

The rows marked new have no counterpart in SPHINCS+ or SPHINCS+C.

Every notion is a definition (an advantage), never an `axiom`.

**In Lean** (`Surface/Notions.lean`). The notions are standard-model experiments, each a `ProbComp Bool` for a hash family `H : Hashes Id`; the file does not import the oracle declaration.

- **Collection (D4).** `Collection` and `Member` are generic. Bonsai's `collection H` has the queries F, G, H and T under one public seed, and its tweak is the pair of the role and the address (`Tweak`), which settles RB-T8. The members are `memberF`, `memberH`, `memberT n` (for $n = 18$ and $n = 53$) and `memberG`; the tweaks of `memberG` are the one-time keys, by the address of their digit hash.
- **Validity.** DIST and the disjointness of challenge and collection tweaks are one condition `Valid` on all queries of the first stage, checked at the end; an adversary that violates it loses. The games have no cap on the number of targets: the target counts are statements about the reductions.
- **Second stage.** It receives the public seed and the list of challenge queries, and has no oracle: the hash is a function.
- **The rows.** SM-TCR is `tcrAdvantage`, SM-PRE `preAdvantage`, SM-UD `udAdvantage`, SM-DSPR `dsprAdvantage`, S-TCR(Prop) `sTcrAdvantage` with the predicate `qualifies` and the smallest-counter search `smallest`, and SM-PRE with uniform targets `preUAdvantage`. PRF is VCVio's `PRFScheme.prfAdvantage`, for `prfK`, `prfSeed` (input: the public seed and the address) and `prfPrf`. A-PRF-MSG and A-PRF-SIB are one term: both labels are inputs of BLAKE2b under the one key SK.prf, so one PRF hop replaces both.
- **A-FORS-SK.** The game sequence reduces to T-openPRE of F (`openPreAdvantage`), the notion of L7; L7 (`Roadmap.L7.openPreAdvantage_le`) bounds it by SM-DSPR plus three times SM-TCR.
- **Targets.** The column Targets is proven for every adversary of T6-B against a notion with targets: A-TCR-H ($q_4$), A-TCR-T18 ($q_5$), A-TCR-T53 ($q_6$), A-TCR-F at the FORS leaves ($q_7$), A-FORS-SK ($q_8$), A-PREU-H ($q_{\text{sib}}$), A-STCR-G ($q_G$), A-UD-F and A-PRE-F ($q_2$) and A-TCR-F in the chains ($q_3$) (`Bonsai/T6BCounts.lean`, `Bonsai/T6BCountsOpen.lean`, `Bonsai/T6BCountsWots.lean`). The queries of the adversaries against A-PRF-K ($q_K$) and A-ITSR ($q_s$) are bounded. The adversary against A-PRF-SEED asks at most $q_1$ distinct inputs, and the adversary against the PRF of SK.prf (A-PRF-MSG and A-PRF-SIB) at most $q_{\text{sib}}$ distinct sibling inputs and $q_s \cdot$ candidates randomizer candidates, with 1 candidate per signing query for a custody key and at most $2^{32}$ for a regular key ([target counts](proof-compositional.md#target-counts)).
- **A-ITSR.** `itsr H mode` is D10 for the digest D(I(·)): the oracle takes a public key and a message, draws uniform randomizers, at most $2^{32}$, until the key mode accepts the position of the digest, and answers with the accepted one. For a custody key that is the first randomizer, as in D10.

## The random-oracle declaration

`Surface/Oracle.lean` is the only place where BLAKE2 is replaced by random oracles. It declares four independent oracles. Each oracle input is exactly the byte string that the specification hashes, and for the keyed oracles the key is part of the input:

- unkeyed BLAKE2s-256 truncated to 20 bytes;
- unkeyed BLAKE2b-512;
- BLAKE2b-512 keyed by 40 bytes;
- BLAKE2b-512 keyed by 20 bytes.

So an oracle point is a triple: (primitive, key where applicable, exact input bytes).

The file also says how the specification is run against them: the `Hashes` structure (see [project layout](layout.md)) instantiated with VCVio's caching oracle. This is a modelling choice, not a Lean axiom. The theorems below the ROM line are about the oracle experiment, and the claim that BLAKE2 behaves like these oracles (A-ROM) is stated in the file header.

This declaration is B6 in its idealized form. Milestone S and its regular-mode extension are proven against it. It hides the internal structure of BLAKE2. The step from the iterated hash to a per-role random oracle is a stretch goal ([stretch-b6.md](stretch-b6.md)). The model of that step, two ideal compression functions with BLAKE2 composed from them as `Surface/Blake2.lean` composes it, is `Surface/Compression.lean`. The theorems below the ROM line do not use it, and the release theorems rest on the declaration above. Its release statements are `Compression.CustodyBoundC` and `Compression.RegularBoundC`. They hold at the constants of the shared-budget release theorems with the losses of B6-C added to $\eta$ (`custody_releaseC`, `regular_releaseC` in `Audit.lean`), by the simulation bound `ROM.B6C.simulates` ([B6-C in Lean](stretch-b6.md#in-lean)). The compression model assumes only that the two compression functions are random functions of (chaining value, block, counter, final flag); its cost model counts compressions and bounds the signed messages to fewer than $2^{64}$ bytes.

## Hypotheses on signers and game semantics

`Surface/Assumptions.lean` lists everything that the release statements on security assume, each with the file that states it and the way it enters a statement:

| Assumption | Kind | Stated in |
| --- | --- | --- |
| A-ROM, the four BLAKE2 primitives as random oracles | model: the handler of `Games.advantage` | `Surface/Oracle.lean` |
| B6-C, the two compression functions as random functions, in place of A-ROM | model: the handler of `Compression.advantage`, for `CustodyBoundC` and `RegularBoundC` only | `Surface/Compression.lean` |
| at most $q$ hash queries and $q_s$ signing queries | premise `Adversary.QueryBound A q qs` | `Surface/Games.lean` |
| the signing budget | premise `qs ≤ signingBudget mode` | `Surface/Assumptions.lean` |
| the smallest qualifying counter | by construction of `Games.experiment` | `Surface/Games.lean` |
| one public seed per key, one key | by construction of `Games.experiment` | `Surface/Games.lean` |

A release theorem has no hypotheses of its own ([CI](review-guide.md#ci), check 2), so this list is complete: what a release theorem assumes is what the definitions in its statement say.

The premise of the security statements about the signer is `qs ≤ Surface.signingBudget mode`: the signing budget, $q_s \le 2^{21}$ for regular keys and $q_s \le 2^{28}$ for custody keys. It is not a cryptographic assumption. A deployment must enforce the budget. The premise is written out in `Statements.Bound`, `Statements.LowerOrder` and `Compression.BoundC`; there is no structure of signer hypotheses, since the budget is the only one.

Two further conditions hold in the experiment by construction, so they are not premises:

- **Smallest qualifying counter** (gives OTS2, D2's one query per address, and D14's DIST). The experiment's signing oracle is `Surface.Spec.sign`, which takes the smallest qualifying counter for the randomizer and for each one-time key. A deployed signer has the property when it computes `Surface.Spec.sign`: for the Rust signer this is the refinement of RB-SIGN ([refinement with Aeneas](rust-refinement.md#refinement-with-aeneas)).
- **One public seed per key** (single-key statement, O1). The experiment has one key and samples its public seed S uniformly and independently of K. A deployment must give each key a fresh uniform S.

The experiment `Surface.Games.experiment mode A` (`Surface/Games.lean`) is single-key EU-CMA (D1) at the level of bytes:

- K (40 bytes) and S (20 bytes) are uniform and independent, and the key is `keyGen` of them.
- The adversary receives the 40 public-key bytes S ‖ PK.root. It may sample uniformly, query the hash oracles, and query the signing oracle, which answers a message with the 7,812 signature bytes of `sign`, or with `none` (`Option Bytes`).
- The adversary outputs a message and a signature as byte strings. It wins if the byte-level `verify` accepts them under the public key and the message was never submitted to the signing oracle, including queries answered with `none`.
- Key generation, signing, the adversary and the final verification query the same hash oracles. `Surface.Games.advantage` answers them with VCVio's lazily sampled random oracle, starting from an empty table.

`Adversary.QueryBound A q qs` is the cost model of [goals.md](goals.md): on every execution path, the adversary followed by the verification of its output makes at most $q$ hash queries, repeated queries counted each time, and the adversary makes at most $q_s$ signing queries. Hashes made by key generation and by the signing oracle are not counted. Counting the verification in $q$ is the standard convention of random-oracle proofs, and an adversary that does not verify its output is covered with $q + 656$ in place of $q$ ([the convention on $q$](goals.md#security-level)).

Exhausted searches are part of the game rather than a hypothesis. The specification (spec section 5) ends signing without a signature when a counter search is exhausted, so `Surface.Spec.sign` returns `none`. In the experiment, a signing query that returns `none` answers the adversary with failure. $\eta$ receives its exhaustion term from the residual event "honest search exhausted" of the extraction (`Bonsai.ResidualKind.searchExhausted`): the adversary wins and an honest counter search of a one-time key on the path of its forgery is exhausted. In the direct finish this event has probability at most $2^{-1496310}$ in both key modes (PROB2, `ROM.prEvent_residualWin_searchExhausted_le`). The bound of the hidden inputs adds the same term once more (`ROM.prEvent_hiddenWin_le`). That a signing query of a custody key returns `none` is bounded separately, with the same bound (`ROM.prEvent_signed_none_le_of_custody`). The randomizer search of a regular key as a sequential search is not proven, and the EU-CMA bound does not need it: a signing query answered with `none` is not an event of the extraction.
