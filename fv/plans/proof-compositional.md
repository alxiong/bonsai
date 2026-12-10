# Compositional finish (optional)

Part of the [formal verification plan](../PLAN.md). Read with: [proof-direct.md](proof-direct.md), [assumptions.md](assumptions.md), `fv/sphincs-roadmap.typ`.

T6-B is T6 with the departures of [Bonsai departures](review-guide.md#bonsai-departures). Its statement is the sum of the right-hand column of the table in [the game sequence](proof-direct.md#the-game-sequence), as a per-adversary inequality in the standard model: for every hash family $H$ and every forger $\mathcal A$, explicit adversaries $\mathcal B_i = R_i(\mathcal A)$ satisfy $\mathrm{Adv}_H(\mathcal A) \le \sum_i \mathrm{Adv}_{i,H}(\mathcal B_i) + \Pr[\text{exhaustion}]$, with the challenge queries of each $\mathcal B_i$ bounded by its count. The adversaries must be explicit: for a fixed hash family, an adversary that is only claimed to exist can have advantage 1.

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
| The split | a win of `game3` is one of nine events, so the advantage is at most the three PRF terms plus their probabilities | `Bonsai.T6B.advantage_le_events` |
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
| `WotsEv` | a collision of F in a chain, a digit-hash collision or a hidden chain value | G3.4 → G4 | `(wotsC H).advantage`, then `Bonsai.Collection.wotsC_advantage_le` |
| `UnrevealedEv` | all FORS secrets honest, and one not revealed | G4 | `openPreAdvantage` for `memberF`, then L7 |
| `ExhaustedEv` | an honest counter search on the path is exhausted | — | none: a term of the bound |

## What remains

**T6-B, the reductions of the nine events.** For each event of the table above but the last, an explicit adversary `R(A)` and the statement `Pr{let o ← game3 H mode A}[Ev H mode o] ≤ Adv(R(A))` for the notion of its row. Then T6-B is `advantage_le_events` with these bounds and the bound of `WotsEv` by `wotsC_advantage_le`, and it can be stated in `Surface/Statements.lean`. None of the eight reductions is started. What each needs:

- **ITSR.** The ITSR oracle draws fresh randomizers for every query, and `game3` answers a repeated message with the randomizer it found before; the reduction answers a repeated message from its own record. The randomizer candidates of `game3` are the first 20 bytes of lazily sampled 64-byte values, and the ITSR oracle draws 20-byte values (`Bonsai.T6B.first20_uniform`).
- **The collision classes and the sibling preimage.** In the first stage, without the public seed, the reduction computes the honest structure of all positions with its own tables `sec` and `sib`, through the collection oracle and, for the attacked role, the challenge oracle. The honest structure is computed by the functions of the specification under the public seed, so the reduction needs a hash family that evaluates the roles through the oracles and a congruence that the result is `Bonsai.Honest.* (hk H S sec sib)`: `Bonsai.Sim` requires the same public seed on both sides and needs a form with the roles related across the hidden seed. In the second stage it runs the adversary under `S` and searches its targets for the collision of the extraction event.
- **The WOTS+C hop.** The reduction asks the signing oracle of the WOTS+C game for every one-time key, with the node that the key signs (OTS1), and builds the trees from the returned public keys. The game draws the one-time secrets uniformly, as `game3` does.
- **The FORS secrets.** The reduction plants every FORS secret as a target of T-openPRE and opens the secrets that the signing answers reveal.
- **Target counts.** The notions have no cap on the number of targets; the count of each reduction's challenge queries from `Roadmap.Counts` is a separate statement.

**T7-B is deferred.** Classically it would restate the direct finish with a worse constant: about 155.7 bits ($c \approx 19.1$ and $20.3$, `Numerics.Num3C`) against the 158.91 and 158.51 bits of the proven shared-budget finish. T6-B is the part with lasting value: it has the shape of the literature, and a quantum statement takes the generic bounds as hypotheses. B1, B2, B4 and B5 are not started. They cannot be stated against the notions as they are: each notion of `Surface/Notions.lean` is an experiment for one fixed hash family `H : Hashes Id` and evaluates `H` as a function, so no query count bounds a second stage. A generic bound needs either the notions and the reductions written over a hash oracle, or a probability measure on hash families (an infinite product over the countable type `Point`) with a transfer from the lazily sampled oracle of `Surface/Games.lean`; both change `Surface/Notions.lean`, and the first is recorded as an option in [open-items.md](open-items.md). `ROM.T7B.experiment_eq_simulateQ` relates the experiments for one table. B4 and the multi-target DSPR of B5 have no proven classical constant in the sources (RB-B4, RB-B5).
