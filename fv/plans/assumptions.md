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

## The random-oracle declaration

`Surface/Oracle.lean` is the only place where BLAKE2 is replaced by random oracles. It declares four independent oracles. Each oracle input is exactly the byte string that the specification hashes, and for the keyed oracles the key is part of the input:

- unkeyed BLAKE2s-256 truncated to 20 bytes;
- unkeyed BLAKE2b-512;
- BLAKE2b-512 keyed by 40 bytes;
- BLAKE2b-512 keyed by 20 bytes.

So an oracle point is a triple: (primitive, key where applicable, exact input bytes).

The file also says how the specification is run against them: the `Hashes` structure (see [project layout](layout.md)) instantiated with VCVio's caching oracle. This is a modelling choice, not a Lean axiom. The theorems below the ROM line are about the oracle experiment, and the claim that BLAKE2 behaves like these oracles (A-ROM) is stated in the file header.

This declaration is B6 in its idealized form. Milestone S and its regular-mode extension are proven against it. It hides the internal structure of BLAKE2. The step from the iterated hash to a per-role random oracle is a stretch goal ([stretch-b6.md](stretch-b6.md)).

## Hypotheses on signers and game semantics

These enter as fields of a structure `Surface.SignerHyp`, not as cryptographic assumptions:

- Each signer uses the smallest qualifying counter (gives OTS2, D2's one query per address, and D14's DIST).
- The signing budget is $2^{21}$ for regular keys and $2^{28}$ for custody keys.
- Each key has its own public seed S (single-key statement, O1).

Exhausted searches are part of the game rather than a hypothesis. The specification (spec section 5) ends signing without a signature when a counter search is exhausted, so `Surface.Spec.sign` returns `none`. In the experiment, a signing query that returns `none` answers the adversary with failure. PROB2 bounds the probability of any such failure, which enters $\eta$.
