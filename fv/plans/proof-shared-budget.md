# Shared budget (research target)

Part of the [formal verification plan](../PLAN.md). Read with: [proof-direct.md](proof-direct.md), [proof-coverage.md](proof-coverage.md).

## Accounting

The shared-budget finish bounds the union of the events of [the game sequence](proof-direct.md#the-game-sequence) instead of their sum, charging each oracle query once:

- R1 and R5 map each query to at most one honest target, so one query can trigger at most one event of each kind.
- R3, the first-hit lemma, bounds the probability that some query triggers an event by the sum over queries of the expected conditional probability, given the history, that this query triggers one.
- R4 gives the per-query bounds:
  - up to $2 \cdot 2^{-160}$ at a point of F with a hidden honest input: the answer is the honest value at the address (a collision), or the payload is the hidden input, and both are events;
  - $2^{-160}$ at other points;
  - for queries to D, the covered fraction of the final signing history.

With every event in one experiment the accounting gives $c = 2 + \mathbb{E}[(X - 2 \cdot 2^{-160})^+] \cdot 2^{160}$, where $X$ is the covered fraction of the final history: the adversary sees the history before it chooses between queries to D and queries to F. NUM2 bounds $\mathbb{E}[X]$ only, which gives $c \le 2 + \tfrac18$ for custody keys and $c \le 2 + \tfrac14$ for regular keys.

The proven part charges once the queries whose events are bounded in the run of the direct finish itself. The constants are $c = \tfrac{25}{8} + 2/2^{160}$ for custody keys and $c = \tfrac{59}{16} + 2/2^{160}$ for regular keys ([what is proven](#what-is-proven)). The events that are bounded in other experiments, and the covered digests, are added ([what stays additive](#what-stays-additive)).

## What is proven

The release theorems are `custody_release_shared` and `regular_release_shared` (`Audit.lean`), with the lower-order terms of the direct finish:

| Key mode | $c$ | $160 - \log_2 c$ | Direct finish |
| --- | --- | --- | --- |
| custody | $\tfrac{25}{8} + 2/2^{160}$ | about 158.36 | $\tfrac{41}{8} + 2/2^{160}$, about 157.64 |
| regular | $\tfrac{59}{16} + 2/2^{160}$ | about 158.12 | $\tfrac{109}{16} + 2/2^{160}$, about 157.23 |

### Potentials add

`ROM/JointPotential.lean` is generic. `ROM.Credit so P Φ` says that $\Phi$ is a potential for the event $P$ under a handler: no step lowers $\Phi$, and from a state without $P$ one step reaches $P$ with probability at most $w$ and raises $\Phi$ by at least $w$ on every outcome. These are the hypotheses of VCVio's `OracleComp.expected_credit_of_increments`.

- `ROM.Credit.prEvent_le`: the probability of $P$ at the end of a run is at most the expectation of the final potential. This is R3 for one experiment.
- `ROM.Credit.or`: the sum of two potentials is a potential for the disjunction of their events.
- `ROM.credit_freshHit`: the potential of a fresh hit (`ROM.FreshHit`) that charges a fresh sample of a non-honest owner only at the points of a class that contains every point with a possible hit. `ROM.credit_pair`: the potential of a pair hit (`ROM.PairHit`).
- `ROM.prEvent_freshHit_or_pairHit_le`: a fresh hit or a pair hit has probability at most $N \cdot \varepsilon$, where $N$ bounds the charged samples and the linked pairs together.

The budget is used once, after the potentials are added: the charged samples of the two potentials are different entries of the log, so their number is at most the number of hash queries with non-honest owners.

### One target per point

`ROM/SharedBudget.lean` applies this to `ROM.directRun`. The state at the end of the phase before the adversary designates at most one target node for every point (`ROM.Shared.jointTarget`):

1. at a digit-hash point, the digit hash of the accepted counter of the one-time key with that address;
2. at a point of H at the address of a derived sibling, the value of that sibling;
3. at any other point of F, H or T, the node of the honest call with the role and address of the point.

A digit-hash point is no point of F, H or T (`ROM.Shared.blake2s_of_decode_G`, R1), and no honest computation evaluates H at the address of a derived sibling. A collision of F, H or T, a digit-hash collision and the preimage of a derived sibling are each a fresh answer of a query of the adversary or of the final verification whose node is the target of its point (`ROM.Shared.freshHit_of_targetWin`). A message-dependent point (randomizer, I, D) has no target.

- `ROM.prEvent_targetWin_le`, both key modes: the three classes together have probability at most $q/2^{160}$. The direct finish has $q/2^{160}$ for each.
- `ROM.prEvent_targetWin_or_guess_le`, custody keys: the three classes and the guessed randomizers together have probability at most $q/2^{160}$. A query to the first digest stage I is in at most one pair with a randomizer point, and is charged for that pair; every other query is charged for the target of its point (`ROM.Shared.count_le`).

### Regular keys: the accepted randomizers

`ROM/SharedRegular.lean` charges the target hits and the event that the signer accepts a randomizer that the adversary prepared (`ROM.Coverage.BadAt`) once. The potential of that event (`ROM.Coverage.guessPot`) is not a credit: one step is a whole signing query, and a hash query raises it in expectation. It grows only at a fresh answer at a point of the digest D (`ROM.Coverage.guessPot_record_le`), so the event is bounded by the expectation of a count:

- `ROM.Coverage.expected_guessCount_le`: `guessPot` plus $w/2^{9}$ times the number of digest queries that the adversary has left out of $q$ has non-increasing expectation over the adversary's stage. It is `expected_guessPot_le` with the number of digest queries in place of the number of all hash queries.
- `ROM.Coverage.prEvent_badAt_le_tsum`, `ROM.prEvent_suffix_badAt_le_tsum`: the event has probability at most the expectation of $1/(2^{160} - (q + 2^{32}))$ times the number of digest points with a non-honest owner.
- `ROM.prEvent_targetWin_or_badAt_le`: the target hits and the accepted randomizers together have probability at most $q/(2^{160} - (q + 2^{32}))$, the bound of the second event alone. The two expectations are added, and the two counts are together at most $q$ (`ROM.count_regular_le`).

### The assembly

`ROM/SharedAssembly.lean` adds the bounds (`ROM.sharedBound_custody`, `ROM.sharedBound_regular`) and sorts the constants (`ROM.custodyBoundShared`, `ROM.regularBoundShared`).

| Event | Queries that it charges | Experiment | Custody keys | Regular keys |
| --- | --- | --- | --- | --- |
| target hits: a collision of F, H or T, a digit-hash collision, the preimage of a derived sibling; with the guessed randomizers (custody) or the accepted randomizers (regular) | F, H, T, G, and I (custody) or D (regular) | the run | $q/2^{160}$ | $q/(2^{160} - (q + 2^{32}))$ |
| a hidden input | F | the label games, after the hop for K | $q/2^{160} + q/2^{320} + 2^{-1496310}$ | the same |
| a query keyed by SK.prf | BLAKE2b with a 20-byte key | the oblivious oracle, after the hop for K | $q/2^{160} + q/2^{320}$ | the same |
| a covered digest | D | the run | $q/2^{163}$ | $q/2^{162}$ |
| the 512-bit events of the first digest stage | — | the run | $q \cdot q_s/2^{512} + (q + q_s)^2/2^{513}$ | $3(q + 2^{32} q_s)^2/2^{513}$ |
| an exhausted search | — | the run | $2^{-1496310}$ | the same |

For regular keys the first bound is at most $\tfrac{23}{16} \cdot q/2^{160}$ while $59 q < 16 \cdot 2^{160}$ (`ROM.guessBound_le_23`), and the linear bound is at least 1 beyond that. So $c = 1 + 1 + 1 + \tfrac18$ for custody keys and $c = \tfrac{23}{16} + 1 + 1 + \tfrac14$ for regular keys, and each of the two terms $q/2^{320}$ counts $2^{-160}$.

## What stays additive

The target of the accounting is $c = 2$. The proven constant for custody keys is $2$ for the queries to F (a collision and a hidden input), $1$ for the query keyed by SK.prf and $\tfrac18$ for the covered digests.

- **The hidden inputs.** A query to F at the address of a chain step or of a FORS leaf is charged twice: for the honest value at its address and for the hidden payload. Both have probability $2^{-160}$, and both are events of the extraction. The two potentials are in different experiments: the target hits in the run, the hidden inputs in the deferred label game ([the hidden-input events](proof-direct.md#the-hidden-input-events)). The sum is 2 for a query to F, which R4 also gives. It is also 2 for an adversary that makes no query to F; a joint potential would give 1 there, and the constant, the maximum over the queries, would not change.
- **The query keyed by SK.prf.** The event is that the key of a query is SK.prf. In the run its conditional probability given the history is $1/(2^{160} - j)$ after $j$ failed keys, and it comes from the sampling of SK.prf in key generation, not from the answer of the query; it is not an increment of a potential under the random oracle. The proof bounds it in the oblivious run, which does not use SK.prf, by $2^{-160}$ times the number of logged points with a 20-byte key ([the key hops](proof-direct.md#the-key-hops)). These points are no points of F, H, T, G, I or D, so in one experiment the event would share the budget of the target hits at no cost. Two statements would give this:
  - *Exact.* The target hits and the pair hits bounded in the oblivious run: `ROM.credit_freshHit` and `ROM.credit_pair` for the oblivious handler `ROM.oblImpl` with a log of owners, and the events of `ROM/SharedBudget.lean` read on its merged state. Then $c = 2 + \tfrac18$ for custody keys.
  - *With a second-order term.* The run and the oblivious run agree until the event, so the expected number of 20-byte-keyed queries in the oblivious run is at most that in the run plus $q$ times the probability of the event. With the key hops of `ROM/KeyHops.lean` stated for expectations of counts of the query log, the target hits and the query keyed by SK.prf cost $x + x^2$ together, $x = q/2^{160}$, in place of $2x$. A linear bound needs $x < 1/c$ only, so $c$ solves $c = \tfrac{17}{8} + 1/c$: about $2.52$ for custody keys, 158.67 bits.
- **The covered digests.** The rate of a query to D is the coverage of the history extended to $q_s$ signatures (`ROM.keptRate`). It is a martingale under the samples of the signing oracle, and the maximum of a constant and a martingale is a submartingale: an adversary that sees a dense history spends its queries on D. The joint constant of the covered digests and a class of rate $2^{-160}$ is $1 + \mathbb{E}[(X - 2^{-160})^+] \cdot 2^{160}$, and NUM2 bounds only $\mathbb{E}[X] \le 2^{-163}$, which gives the sum $1 + \tfrac18$. Sharing needs a bound on the excess $\mathbb{E}[(X - 2^{-160})^+]$. An estimate for custody keys: $X$ exceeds $2^{-160}$ only if some position has at least 8 signatures, which has probability about $2^{-15}$ at $2^{28}$ signatures, so the excess is about $2^{-14} \cdot 2^{-160}$. This estimate is not certified.

## Generic-attack estimate (provisional)

A linear bound $\mathrm{Adv} \le c \cdot q/2^{160}$ is tested by $\sup_q \mathrm{Adv}(q) \cdot 2^{160}/q$, not by the expected cost of an attack.

The attack has two steps on one revealed one-time signature with digits $d$:

- **Inversion.** The image of a uniform input under a random function has on average two preimages. A query to F at the address of step $d_i - 1$ of chain $i$ is a preimage of the revealed value at step $d_i$ with probability $2 \cdot 2^{-160}$. Each query has one address, so the many revealed values give no multi-target gain.
- **Digit search.** With the value at step $d_i - 1$ of chain $i$, the one-time key signs a node $V'$ of the forger (a FORS public key or a subtree root that it built itself) if the digits of $G(V', c')$ are $d - e_i + e_j$ for some $j \ne i$: one digit lowered and another raised, since the digit sum is 232. Each such vector with leading bit zero is one value of G.

The forger finishes with a message whose digest has the position of the one-time key, which costs about $2^{32}$ queries to I and D, and a fresh $V'$ costs about $2^{15}$ hashes for $2^{32}$ counters.

With $x_1$ and $x_2$ the queries of the two steps in units of $2^{160}$:

| Order | Targets of the digit search | $\mathrm{Adv}$ | $\sup_q \mathrm{Adv}(q) \cdot 2^{160}/q$ |
| --- | --- | --- | --- |
| inversion of a chosen chain, then the digit search | at most 52 | $(1 - e^{-2 x_1})(1 - e^{-52 x_2})$ | about 1.22, at $q \approx 2^{158.1}$ |
| the digit search over all pairs $(i, j)$, then the inversion of the chain $i$ of the hit | at most $53 \cdot 52 = 2756$ | $(1 - e^{-2 x_1})(1 - e^{-2756 x_2})$ | about 1.83, at $q \approx 2^{155.5}$, where $\mathrm{Adv} \approx 0.078$ |

The expected cost of the first order is about $2^{159.1}$. The second order shows that no bound with $c$ below about $1.83$ holds for 20-byte nodes: at most about 159.13 bits.

The union of the events has the floor $c = 2$: a query to F hits an event with probability $2 \cdot 2^{-160}$, and the inverted chain value is an event that is not yet a forgery. Between $1.83$ and $2$ a proof would have to count forgeries in place of events.

The estimate is provisional: the attack is not written as an adversary of the game, and the count 2756 assumes a one-time signature whose digits are all between 1 and 6 ([open items](open-items.md)).
