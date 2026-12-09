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

The proven part charges once the queries whose events are bounded in the run of the direct finish itself, and the query keyed by SK.prf with them. The constants are $c = \tfrac{17}{8} + 2/2^{160}$ for custody keys and $c = \tfrac{45}{16} + 2/2^{160}$ for regular keys ([what is proven](#what-is-proven)). For custody keys this is the bound $2 + \tfrac18$ that NUM2 gives for the accounting. The hidden inputs, which are bounded in another experiment, and the covered digests are added ([what stays additive](#what-stays-additive)).

## What is proven

The release theorems are in `Audit.lean`, registered with `#release`. Their lower-order terms $\eta$ are those of the direct finish, and their axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Key mode | Events on one query budget | $c$ | $160 - \log_2 c$ |
| --- | --- | --- | --- | --- |
| `custody_release_shared_prf` | custody | the target hits, the guessed randomizers and the query keyed by SK.prf | $\tfrac{17}{8} + 2/2^{160}$, about 2.125 | about 158.91 |
| `regular_release_shared_prf` | regular | the target hits, the accepted randomizers and the query keyed by SK.prf | $\tfrac{45}{16} + 2/2^{160}$, about 2.8125 | about 158.51 |
| `custody_release_shared` | custody | the target hits and the guessed randomizers | $\tfrac{25}{8} + 2/2^{160}$ | about 158.36 |
| `regular_release_shared` | regular | the target hits and the accepted randomizers | $\tfrac{59}{16} + 2/2^{160}$ | about 158.12 |
| `custody_release` | custody | none (direct finish) | $\tfrac{41}{8} + 2/2^{160}$ | about 157.64 |
| `regular_release` | regular | none (direct finish) | $\tfrac{109}{16} + 2/2^{160}$ | about 157.23 |

The target hits are the collisions of F, H and T, the digit-hash collision and the preimage of a derived sibling ([one target per point](#one-target-per-point)).

### Potentials add

`ROM.Credit so P Φ` (`ROM/Collision.lean`) says that $\Phi$ is a potential for the event $P$ under a handler: no step lowers $\Phi$, and from a state without $P$ one step reaches $P$ with probability at most $w$ and raises $\Phi$ by at least $w$ on every outcome. These are the hypotheses of VCVio's `OracleComp.expected_credit_of_increments`.

- `ROM.Credit.prEvent_le` (`ROM/Collision.lean`): the probability of $P$ at the end of a run is at most the expectation of the final potential. This is R3 for one experiment.
- `ROM.Credit.or` (`ROM/Collision.lean`): the sum of two potentials is a potential for the disjunction of their events.
- `ROM.credit_freshHit` (`ROM/Target.lean`): the potential of a fresh hit (`ROM.FreshHit`) that charges a fresh sample of a non-honest owner only at the points of a class that contains every point with a possible hit (`ROM.freshClassCount`). `ROM.credit_pair` (`ROM/CoveragePairs.lean`): the potential of a pair hit (`ROM.PairHit`), $\varepsilon$ times the number of linked pairs of the log. The bounds of one event against the whole budget, `ROM.prEvent_freshHit_le` and `ROM.prEvent_pairHit_le`, are proven through these credits.
- `ROM.prEvent_freshHit_or_pairHit_le` (`ROM/JointPotential.lean`): a fresh hit or a pair hit has probability at most $N \cdot \varepsilon$, where $N$ bounds the charged samples and the linked pairs together.

The budget is used once, after the potentials are added: the charged samples of the two potentials are different entries of the log, so their number is at most the number of hash queries with non-honest owners.

### One target per point

`ROM/SharedBudget.lean` applies this to `ROM.directRun`. The state at the end of the phase before the adversary designates at most one target node for every point (`ROM.Shared.jointTarget`):

1. at a digit-hash point, the digit hash of the accepted counter of the one-time key with that address;
2. at a point of H at the address of a derived sibling, the value of that sibling;
3. at any other point of F, H or T, the node of the honest call with the role and address of the point.

A digit-hash point is no point of F, H or T (`Bonsai.Enc.blake2s_of_decode_G`, R1), and no honest computation evaluates H at the address of a derived sibling. A collision of F, H or T, a digit-hash collision and the preimage of a derived sibling are each a fresh answer of a query of the adversary or of the final verification whose node is the target of its point (`ROM.Shared.freshHit_of_targetWin`). For the preimage of a derived sibling this is `ROM.Sibling.siblingHit_of_residualWin` (`ROM/Sibling.lean`), which states the forged point with its address; `ROM.Sibling.targetHit_of_residualWin` of the direct finish is derived from it. A message-dependent point (randomizer, I, D) has no target.

- `ROM.prEvent_targetWin_le`, both key modes: the three classes together have probability at most $q/2^{160}$. The direct finish has $q/2^{160}$ for each.
- `ROM.prEvent_targetWin_or_guess_le`, custody keys: the three classes and the guessed randomizers together have probability at most $q/2^{160}$. A query to the first digest stage I is in at most one pair with a randomizer point, and is charged for that pair; every other query is charged for the target of its point (`ROM.Shared.count_le`).

### Regular keys: the accepted randomizers

`ROM/SharedRegular.lean` charges the target hits and the event that the signer accepts a randomizer that the adversary prepared (`ROM.Coverage.BadAt`) once. The potential of that event (`ROM.Coverage.guessPot`) is not a credit: one step is a whole signing query, and a hash query raises it in expectation. It grows only at a fresh answer at a point of the digest D (`ROM.Coverage.guessPot_record_le`, `ROM/CoverageRegularGuess.lean`), so the event is bounded by the expectation of a count:

- `ROM.Coverage.expected_guessCount_le` (`ROM/CoverageRegularGuess.lean`): `ROM.Coverage.guessCount`, which is `guessPot` plus $w/2^{9}$ for every digest query that the adversary has left out of a budget $b$, has non-increasing expectation over the adversary's stage. The digest queries made are the digest points with a non-honest owner (`ROM.Coverage.otherDigests`). `ROM.Coverage.expected_guessPot_le` of the direct finish is the instance whose budget is the number of all hash queries that the adversary has left.
- `ROM.Coverage.prEvent_badAt_le_tsum`, `ROM.prEvent_suffix_badAt_le_tsum`: the event has probability at most the expectation of $1/(2^{160} - (q + 2^{32}))$ times the number of digest points with a non-honest owner, at the end of the adversary's stage and at the end of the run. The event at the end of the run is the event at the end of the adversary's stage (`ROM.badAt_stage_of_final`).
- `ROM.prEvent_targetWin_or_badAt_le`: the target hits and the accepted randomizers together have probability at most $q/(2^{160} - (q + 2^{32}))$, the bound of the second event alone. The two expectations are added, and the two counts are together at most $q$ (`ROM.count_regular_le`).

### The query keyed by SK.prf

`ROM/SharedPrf.lean` charges a query keyed by SK.prf to the budget of the events above. Its headlines are on `ROM.directRunQ`, the run of the direct finish with a query log ([the key hops](proof-direct.md#the-key-hops)):

- `ROM.prEvent_targetWin_or_guess_or_prf_le`, custody keys: the target hits, a guessed randomizer and a logged query keyed by SK.prf together have probability at most $q/2^{160} + q/2^{320}$.
- `ROM.prEvent_targetWin_or_badAt_or_prf_le`, regular keys with $q + 2^{32} < 2^{160}$: the target hits, an accepted randomizer that the adversary prepared (`ROM.Coverage.BadAt`) and a logged query keyed by SK.prf together have probability at most $q/(2^{160} - (q + 2^{32})) + q/2^{320}$.

The first summands are the bounds of the events without the query keyed by SK.prf, and $q/2^{320}$ is the query keyed by K. The bounds have no second-order term.

The event is that the key of a query is SK.prf. In the run its conditional probability given the history is $1/(2^{160} - j)$ after $j$ failed keys, and it comes from the sampling of SK.prf in key generation, not from the answer of the query; it is not an increment of a potential under the random oracle. It is bounded in the oblivious run for SK.prf, which does not use the key, so that the key is independent of the query log ([the key hops](proof-direct.md#the-key-hops)). A point with a target, a point of the first digest stage I and a point of the digest D are unkeyed (`ROM.unkeyed_of_jointTarget`, `ROM.unkeyed_of_iArgs`, `ROM.unkeyed_of_isRole_D`), so a query that the other events charge is no query with a 20-byte key. The potentials of the run are moved to the oblivious run through the query log:

1. **Stopping.** `ROM/Stopped.lean` is generic. `ROM.stopAt so B` is the handler `so` stopped at a state predicate `B`: from a state without `B` it answers like `so`, and from a state with `B` it answers with a default value and leaves the state.
   - `ROM.prEvent_and_not_le_stopAt`: an event of a run of `so` that ends without `B` is an event of the stopped run.
   - `ROM.map_run_stopAt_evalDistEq`: an observation of the state that `so` keeps fixed from a state with `B` on has the same law at the end of both runs. It is an instance of VCVio's `OracleComp.map_run_simulateQ_evalDistEq_of_eq_until_stopped`.
   - `ROM.exists_run_of_stopAt`: the final state of a stopped run is below the final state of some run of `so`, for a preorder in which the steps of `so` ascend.
   - `ROM.map_run_simulateQ_evalDistEq_of_eq_or_stopped` extends the lemma of VCVio to two handlers that differ on the step that reaches a stopping state, when that step gives the observation one value under both.
2. **The stopped run.** The run is stopped at the first query keyed by K or by SK.prf. A potential of the random oracle is a potential of the handler with a query log and of the stopped handler (`ROM.Credit.extendState`, `ROM.Credit.stopAt`). At the end of the stopped run the charged samples of a potential are entries of the query log at unkeyed points before the stopping query (`ROM.stopAt_count_inv`, `ROM.stopped_facts`). The pairs of a guessed randomizer of a custody key are counted with the invariants of a run that the stopped run begins (`ROM.custody_count_le`).
3. **Unstopping.** The number of entries of a class before the stopping query is fixed from the stopping query on, so it has the same law in the stopped run and in the run. An event of the run without a stopping query is therefore at most the expectation of the rate times that number at the end of the run (`ROM.prEvent_suffixQ_and_not_stop_le`).
4. **The cost of the query log.** `ROM.prfCost ε K prf l` (`ROM/PrfCost.lean`) is the cost of a query log: $\varepsilon$ for every unkeyed entry before the first entry keyed by K or by SK.prf, and 1 if that entry is keyed by SK.prf. The events or a query keyed by SK.prf, without a query keyed by K, have probability at most the expected cost (`ROM.prEvent_or_key20_and_not_key40_le`). The cost is fixed once the log holds an entry keyed by K or by SK.prf, so it has the same law under the random oracle and under the oblivious oracles for the 40-byte keys and for the 20-byte keys (`ROM.map_obs_coupled_evalDistEq_obl`). `ROM.tsum_prfCost_directRunL_le`: the expected cost is at most $q \cdot \varepsilon$ for $\varepsilon \ge 2^{-160}$, in both key modes. In the oblivious run for SK.prf an unkeyed entry costs $\varepsilon$, an entry with a 20-byte key is keyed by SK.prf with probability at most $2^{-160}$, and these are different entries of a log of at most $q$ points.

The query keyed by K costs $q/2^{320}$ (`ROM.prEvent_keyQueried_le`, `ROM.prEvent_directRunQ_or_prf_le`). The cost of the log is fixed from a query keyed by K on, so its transfer through the hop for K is exact, and no term $q \cdot q/2^{320}$ appears.

For a regular key the bound of the accepted randomizers (`ROM.Coverage.prEvent_badAt_le_tsum`) is no potential of the handler. It holds for every computation in the place of the adversary, and it is applied to the stopped adversary `ROM.stopComp`, the adversary until its first query keyed by K or by SK.prf:

- `ROM.prEvent_advRunQ_and_not_stop_le`: an event of the adversary's stage without such a query is an event of the stage of the stopped adversary.
- `ROM.map_advRunQ_stopComp_evalDistEq`: the query log of the stopped adversary has the law of the query log of the adversary before the stopping query.
- `ROM.prEvent_suffixQ_badAt_and_not_stop_le` is the bound of the accepted randomizers without a stopping query, and `ROM.prEvent_suffixQ_regular_le` adds the target hits: the two classes of charged entries, the unkeyed points that are not message-dependent and the points of the digest D, are disjoint.

### The assembly

`ROM/SharedPrfAssembly.lean` adds the bounds (`ROM.prfBound_custody`, `ROM.prfBound_regular`) and sorts the constants (`ROM.custodyBoundPrf`, `ROM.regularBoundPrf`, tagged `@[roadmap "NUM3"]`). Its events:

| Event | Queries that it charges | Experiment | Custody keys | Regular keys |
| --- | --- | --- | --- | --- |
| target hits: a collision of F, H or T, a digit-hash collision, the preimage of a derived sibling; with the guessed randomizers (custody) or the accepted randomizers (regular); with a query keyed by SK.prf or by K | F, H, T, G, and I (custody) or D (regular); BLAKE2b with a 20-byte or a 40-byte key | the run, stopped at the first query keyed by K or by SK.prf; the cost of the query log in the oblivious runs | $q/2^{160} + q/2^{320}$ | $q/(2^{160} - (q + 2^{32})) + q/2^{320}$ |
| a hidden input | F | the label games, after the hop for K | $q/2^{160} + q/2^{320} + 2^{-1496310}$ | the same |
| a covered digest | D | the run | $q/2^{163}$ | $q/2^{162}$ |
| the 512-bit events of the first digest stage | — | the run | $q \cdot q_s/2^{512} + (q + q_s)^2/2^{513}$ | $3(q + 2^{32} q_s)^2/2^{513}$ |
| an exhausted search | — | the run | $2^{-1496310}$ | the same |

For regular keys the first bound is at most $\tfrac{25}{16} \cdot q/2^{160} + q/2^{320}$ while $45 q < 16 \cdot 2^{160}$ (`Numerics.Num3.guess_le`), and the linear bound is at least 1 beyond that (`Numerics.Num3.one_le_coe_mul_div`, from `one_le_mul_div_of_le`). So $c = 1 + 1 + \tfrac18 = \tfrac{17}{8}$ for custody keys (`Numerics.Num3.prf_custody_linear_eq`) and $c = \tfrac{25}{16} + 1 + \tfrac14 = \tfrac{45}{16}$ for regular keys (`Numerics.Num3.prf_regular_linear_eq`, `fortyFive_sixteenths`). Each of the two terms $q/2^{320}$, the hop for K in the first class and in the hidden inputs, counts $2^{-160}$.

`ROM/SharedAssembly.lean` (`ROM.sharedBound_custody`, `ROM.sharedBound_regular`, `ROM.custodyBoundShared`, `ROM.regularBoundShared`) has the query keyed by SK.prf as a row of its own, bounded in the oblivious run after the hop for K by $q/2^{160} + q/2^{320}$ (`ROM.prEvent_prfQueried_le`), and the first row without the keyed queries, with $q/2^{160}$ and $q/(2^{160} - (q + 2^{32}))$. Its constants are $c = 1 + 1 + 1 + \tfrac18 = \tfrac{25}{8}$ for custody keys (`Numerics.Num3.shared_custody_linear_eq`) and $c = \tfrac{23}{16} + 1 + 1 + \tfrac14 = \tfrac{59}{16}$ for regular keys (`Numerics.Num3.shared_regular_linear_eq`, `fiftyNine_sixteenths`): its first bound is at most $\tfrac{23}{16} \cdot q/2^{160}$ while $59 q < 16 \cdot 2^{160}$ (`ROM.guessBound_le_23`, from `Numerics.Num3.div_le_mul_div_23`, a case of `div_le_mul_div_of_le`).

## What stays additive

The target of the accounting is $c = 2$. The proven constant for custody keys is $2$ for the queries to F and the keyed queries, and $\tfrac18$ for the covered digests. Of the $2$, $1$ is the target hits, the guessed randomizers and the query keyed by SK.prf together, and $1$ is the hidden inputs. This is the figure $2 + \tfrac18$ of the accounting, and what remains above $2$ is the excess of the covered digests. For regular keys the rate $1/(2^{160} - (q + 2^{32}))$ of the first class remains too: it gives $\tfrac{25}{16}$ in place of $1$, and the covered digests give $\tfrac14$.

- **The hidden inputs.** A query to F at the address of a chain step or of a FORS leaf is charged twice: for the honest value at its address and for the hidden payload. Both have probability $2^{-160}$, and both are events of the extraction. The two potentials are in different experiments: the target hits in the run, the hidden inputs in the deferred label game ([the hidden-input events](proof-direct.md#the-hidden-input-events)). The sum is 2 for a query to F, which R4 also gives. It is also 2 for an adversary that makes no query to F; a joint potential would give 1 there, and the constant, the maximum over the queries, would not change.
- **The covered digests.** The rate of a query to D is the coverage of the history extended to $q_s$ signatures (`ROM.keptRate`). It is a martingale under the samples of the signing oracle, and the maximum of a constant and a martingale is a submartingale: an adversary that sees a dense history spends its queries on D. The joint constant of the covered digests and a class of rate $2^{-160}$ is $1 + \mathbb{E}[(X - 2^{-160})^+] \cdot 2^{160}$, and NUM2 bounds only $\mathbb{E}[X] \le 2^{-163}$, which gives the sum $1 + \tfrac18$. Sharing needs a bound on the excess $\mathbb{E}[(X - 2^{-160})^+]$. An estimate for custody keys: $X$ exceeds $2^{-160}$ only if some position has at least 8 signatures, which has probability about $2^{-15}$ at $2^{28}$ signatures, so the excess is about $2^{-14} \cdot 2^{-160}$. This estimate is not certified.

## Generic-attack estimate (provisional)

A linear bound $\mathrm{Adv} \le c \cdot q/2^{160}$ is tested by $\sup_q \mathrm{Adv}(q) \cdot 2^{160}/q$, not by the expected cost of an attack.

The attack has two steps on one revealed one-time signature with digits $d$:

- **Inversion.** A query to F at the address of step $d_i - 1$ of chain $i$ gives the revealed value at step $d_i$ if its payload is the hidden input or another preimage of the revealed value. Among $x_1 \cdot 2^{160}$ distinct queries at the address, the hidden input is found with probability exactly $x_1$ (sampling without replacement), and every other query hits the revealed value with probability $2^{-160}$, so another preimage is found with probability $1 - e^{-x_1}$. The inversion succeeds with probability $p_1(x_1) = 1 - (1 - x_1) e^{-x_1}$ for $x_1 \le 1$. The rate per query is $2 \cdot 2^{-160}$ at the start, and $p_1(x) \le 2x$.
- **Digit search.** With the value at step $d_i - 1$ of chain $i$, the one-time key signs a node $V'$ of the forger (a FORS public key or a subtree root that it built itself) if the digits of $G(V', c')$ are $d - e_i + e_j$ for some $j \ne i$: one digit lowered and another raised, since the digit sum is 232. A digit vector with leading bit zero is one 160-bit value of G, so a query to G hits a given target with probability $2^{-160}$.
- **Number of targets.** The targets of the digit search are the ordered pairs $(i, j)$ with $i \ne j$, $d_i \ge 1$ and $d_j \le 6$. A digit vector with $n_0$ digits equal to 0 and $n_7$ digits equal to 7 has $T(d) = (53 - n_0)(53 - n_7) - (53 - n_0 - n_7)$ of them. $T = 53 \cdot 52 = 2756$ exactly when all digits are between 1 and 6, which has probability about $2^{-26.2}$ per accepted digit vector. A typical vector has $T$ about 2045, with about $3.3$ digits equal to 0 and $11.1$ digits equal to 7 in expectation. With the chain $i$ chosen before the search, $T \le 52$. A query to F or G carries the address of one one-time key, so many signatures give no multi-target gain beyond the choice of the one-time key with the largest $T$.

The forger finishes with a message whose digest has the position of the one-time key, which costs about $2^{32}$ queries to I and D, and a fresh $V'$ costs about $2^{15}$ hashes for $2^{32}$ counters.

With a fixed split, $x_1$ queries for the inversion and $x_2$ for the digit search in units of $2^{160}$, $\mathrm{Adv} = p_1(x_1)(1 - e^{-T x_2})$. With an adaptive budget the forger runs the digit search until its first hit, at a time $t$ with density $T e^{-T t}$, and spends the rest of its $X \cdot 2^{160}$ queries on the inversion of the chain $i$ of the hit. For $X \le 1$,

```math
\mathrm{Adv}(X) = \int_0^X T e^{-T t}\, p_1(X - t)\, dt = \left(1 - e^{-TX}\right) - \frac{T}{T-1}\left[(1 - X) e^{-X} - e^{-TX}\right] - \frac{T}{(T-1)^2}\left[e^{-X} - e^{-TX}\right].
```

The adaptive budget dominates every fixed split, and its supremum of $\mathrm{Adv}(X)/X$ is $2 - 2\sqrt{3/T}$ asymptotically in $T$.

| Budget | Targets $T$ of the digit search | $\sup_q \mathrm{Adv}(q) \cdot 2^{160}/q$ |
| --- | --- | --- |
| fixed split, the chain $i$ chosen before the digit search | 52 | about 1.29, at $q \approx 2^{158.3}$ |
| fixed split, the digit search over all pairs $(i, j)$, then the inversion of the chain $i$ of the hit | 2756 | about 1.85, at $q \approx 2^{155.7}$, where $\mathrm{Adv} \approx 0.092$ |
| adaptive, the chain $i$ chosen before the digit search | 52 | about 1.58, at $q \approx 2^{157.5}$ |
| adaptive, all pairs, a typical one-time key | 2045 | about 1.925, at $q \approx 2^{154.7}$, where $\mathrm{Adv} \approx 0.050$ |
| adaptive, all pairs, a one-time key with all digits between 1 and 6 | 2756 | about 1.935, at $q \approx 2^{154.5}$, where $\mathrm{Adv} \approx 0.043$ |

The approximation $1 - e^{-2 x_1}$ of the inversion, which counts the hidden input as one of two independent preimages, is at most $p_1(x_1)$; with it the two fixed splits give about 1.22 and 1.83.

No linear bound with $c$ below about $1.93$ holds for 20-byte nodes: about $1.925$ for a typical one-time key and $1.935$ for the best one. The security level is at most about 159.05 bits.

The union of the events has the floor $c = 2$: a query to F hits an event with probability $2 \cdot 2^{-160}$, and the inverted chain value is an event that is not yet a forgery. The attack does not contradict the floor: every attack that ends in the inversion has $\mathrm{Adv} \le p_1(X) \le 2X$. Between $1.93$ and $2$ a proof would have to count forgeries in place of events.

The estimate is provisional: the attack is not written as an adversary of the game, and G and F are modelled as independent random functions per address ([open items](open-items.md)).
