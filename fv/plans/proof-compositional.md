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

With all terms at their classical values, $c \approx 2^{4.5}$ (NUM3). The constant is not computed: it is the sum of the constants of B1 to B5, which are not proven.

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

### The WOTS part

`Roadmap.Wots.Scheme` is WOTS-TW over a collection: the chain function F as a member, the tweak of every chain step of every instance, and the digits of a message, with the property of L1 as a hypothesis (`Scheme.Lawful`). The game of D2 (`Scheme.game`) has a first stage without the public parameter, with a signing oracle (a fresh instance key with uniform secrets for each query) and the collection oracle, and a second stage that receives the public parameter and names a signing query, a message and a signature. A run is valid if the signed instances are pairwise distinct and no collection query has the tweak of a chain step of a signed instance.

- **Hybrids.** Hybrid $k$ computes a chain with digit $b$ from a uniform value planted at step $\min(k, b - 1)$. Hybrid 0 is the game, and in hybrid $w - 2$ every signature value with a positive digit is F of a uniform value. The SM-UD adversary `udRed k` plants a challenge at step $k$ of the chains with $b \ge k + 2$ and walks the later steps through the collection oracle; it runs hybrid $k$ in the real world and hybrid $k + 1$ in the ideal world (`prEvent_smUd_udRed`).
- **The last hybrid.** `tcrRed` makes the chain values from the digit on targets of SM-TCR, and `preRed` makes the signature value a target of SM-PRE. A win shows a collision or a preimage by `forgery_cases`; both adversaries search for it among their targets and the chain values of the forged signature (`tcrFind`, `preFind`).
- **T8.** `Counter` is the WOTS+C layer: the digit hash as a member, the predicate, the code word of a digest and the order of the counters. A forgery whose digest has the code word of the honest digest is a collision at a target of S-TCR(Prop) (`stcrRed`); otherwise it is a forgery of WOTS-TW for the code word (`wotsRed`, which searches the counter through the collection oracle).

### The key hops

`Bonsai/T6B.lean` writes the experiment with the hash family of the honest signer as a parameter, separate from the hash family of the adversary's queries and of the final verification. Each PRF adversary runs the experiment with one class of the signer's hashes routed to the function oracle: `redK` routes BLAKE2b keyed by 40 bytes, `redSeed` routes the calls of F at addresses of type 5 or 6, and `redPrf` routes BLAKE2b keyed by 20 bytes. `Bonsai.Sim` turns each routed family into a change of secret. In `game2` the one-time and FORS secrets are values of a lazily sampled random function of the public seed and the address, and the randomizer candidates and the derived siblings are values of a lazily sampled random function of the input bytes.

## What remains

**T6-B, the hops from `game2`.** A bound on $\Pr[\texttt{game2}\ \text{wins}]$ by explicit adversaries against the remaining notions:

| Hop | Notion | What the reduction does |
| --- | --- | --- |
| G2 → G3 | `itsrAdvantage H mode` | answers a signing query with the randomizer of the ITSR oracle; a win whose FORS secrets are all revealed is a covered digest |
| G3 → G3.1 | `tcrAdvantage` for `memberH`; `preUAdvantage` for `memberH` (regular keys) | registers the honest tree and FORS nodes as targets; the derived siblings are uniform targets |
| G3.1 → G3.3 | `tcrAdvantage` for `memberT 18` and `memberT 53` | registers the honest public keys as targets |
| G3.3 → G3.4 | `tcrAdvantage` for `memberF` | registers the honest FORS leaves as targets |
| G3.4 → G4 | `(wotsC H).advantage`, then `Bonsai.Collection.wotsC_advantage_le` | builds the structure with the signing oracle of the WOTS+C game for every one-time key and names the layer of the forged one-time signature |
| G4 | `openPreAdvantage` for `memberF`, then L7 | plants every FORS secret as a target and opens the ones that signatures reveal |
| — | the exhausted search | not a notion: the probability that an honest counter search on the path of the forgery finds no counter, for a hash that is not a random oracle, stays a term of the bound |

Each reduction computes the honest structure of all positions in its first stage, without the public seed, through the challenge and collection oracles, and each needs the count of its challenge queries from `Roadmap.Counts`. The event split of a winning run is `Bonsai.extraction` under the hash family in which the secrets are the values of the random functions. The one-time signature events of `Bonsai.XmssEvent` (`digitCollision`, `chainCollision`, `hiddenChainValue`) are replaced by one event, a forgery of the WOTS+C game.

**T7-B.** B1, B2, B4 and B5 for the experiments of `Surface/Notions.lean` with the hash a sampled table, B3 for `itsr`, the transfer from the lazily sampled oracle of `Surface/Games.lean` to an average over tables (`ROM.T7B.experiment_eq_simulateQ` is its first step), and the constant (NUM3). None is started.
