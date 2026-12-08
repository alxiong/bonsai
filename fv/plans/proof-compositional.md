# Compositional finish (optional)

Part of the [formal verification plan](../PLAN.md). Read with: [proof-direct.md](proof-direct.md), [assumptions.md](assumptions.md), `fv/sphincs-roadmap.typ`.

T6-B is T6 with the departures of [Bonsai departures](review-guide.md#bonsai-departures). Its statement is the sum of the right-hand column of the table in [the game sequence](proof-direct.md#the-game-sequence), as a per-adversary inequality: for every forger $\mathcal A$, explicit adversaries $\mathcal B_i = R_i(\mathcal A)$ exist with $\mathrm{Adv}(\mathcal A) \le \sum_i \mathrm{Adv}_i(\mathcal B_i) + \Pr[\text{I collision}] + \Pr[\text{exhaustion}]$, and with the challenge queries of each $\mathcal B_i$ bounded by its count.

T7-B (compositional) substitutes a generic bound for each term:

| Term | Generic bound | Classical status |
| --- | --- | --- |
| A-PRF-* | B2, key search | routine |
| A-ITSR | B3, with [FORS coverage](proof-coverage.md) | as in the direct finish |
| A-UD-F | B4 | classical bound from lazy sampling (RB-B4) |
| A-TCR-*, A-STCR-G | B1 | routine |
| A-PRE-F, A-PREU-H | B5, PRE part | routine classically: $2(q+1)/2^n$ for the image of a uniform input |
| A-FORS-SK | B5, DSPR part, plus B1 | classical multi-target DSPR bound (RB-B5) |

With all terms at their classical values, $c \approx 2^{4.5}$ (NUM3).
