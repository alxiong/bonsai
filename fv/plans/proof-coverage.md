# FORS coverage: arithmetic and adaptivity

Part of the [formal verification plan](../PLAN.md). Read with: [proof-direct.md](proof-direct.md) (the game sequence), [lemmas.md](lemmas.md) (PROB, NUM, B3).

The coverage bound has two parts with different proofs.

**NUM2 (arithmetic).** In the ideal signing experiment, signatures land at independent uniform positions and indices. Consider a candidate position that $X$ signatures have reached. At most $X^{18}$ of the $2^{180}$ FORS index tuples are covered, so the covered fraction is at most $X^{18}/2^{180}$. Bounding $\mathbb{E}[X^{18}]$ through factorial moments and the corresponding Poisson moments gives:

- $2^{-162.70}$ for regular keys at $2^{21}$ signatures, including the live-position factor $2^{-9}$ ($\log_2$ of the bound in $[-162.70, -162.69]$, `Numerics.Num2.coverageBound_regular_bracket`);
- $2^{-163.48}$ for custody keys at $2^{28}$ ($\log_2$ in $[-163.49, -163.48]$, `coverageBound_custody_bracket`).

Both are below $2^{-160}$ and consistent with `docs/security.md`. NUM2 certifies this average: the expected fraction of covered digests in the ideal experiment is at most $2^{-160}$ at each budget.

**B3 with PROB1, PROB3 and PROB5 (adaptivity).** In Bonsai's game, the adversary sees each signing history before choosing its next queries. For a fixed history, the covered fraction can be far above its average. So the bound applies in expectation, not for every history. The proof obligation:

- After the hops G−1 to G2, signing positions are independent of the adversary's choices, because randomizers are fresh random values.
- Coverage is monotone in the history. So the conditional hit probability of a query to D is at most the covered fraction of the final history, whose expectation NUM2 bounds.
- Three cases need separate treatment:
  - queries to D made before the signature that reveals the covering secret;
  - cached oracle replies;
  - a query to D whose input later becomes a signing input, which requires having guessed the randomizer.
- Both digest stages I and D are covered (PROB5).
- Regular mode adds the first-qualifying randomizer (PROB1) and the live positions (PROB3).

The direct finish needs this obligation with the full budget. The shared-budget finish needs it inside R3.

## B3 in Lean, custody keys

`ROM.coverageBound_custody` (`ROM/CoverageBound.lean`) proves `ROM.CoverageBound .custody` with the bound

```math
\frac{q}{2^{163}} + \Big(\frac{q}{2^{160}} + \frac{q}{2^{320}}\Big) + \frac{q}{2^{160}} + \frac{q \cdot q_s}{2^{512}} + \frac{(q + q_s)^2}{2^{513}} ,
```

which is $\tfrac{17}{8} \cdot q/2^{160}$ plus the last three lower-order terms (`ROM.Coverage.custodyCoverBound_eq`). A win with a covered digest shows one of five events on the final state (`ROM.Coverage.events_of_coveredWin`):

| Event | Bound | Lemma |
| --- | --- | --- |
| a query of the adversary or of the final verification is keyed by SK.prf | $q/2^{160} + q/2^{320}$ | `ROM.prEvent_prfQueried_le` |
| a randomizer is guessed: the signing oracle samples the randomizer of a message, and a query of the adversary to I for that message and that randomizer is older | $q/2^{160}$ | `ROM.prEvent_pairHit_le` |
| a first-stage digest is guessed: the signing oracle samples a digest I, and a query of the adversary to D with that input is older | $q \cdot q_s/2^{512}$ | `ROM.prEvent_pairHit_le` |
| two digests I collide (PROB5) | $(q + q_s)^2/2^{513}$ | `ROM.prEvent_pairHit_le` |
| the digest at a point of D that the adversary or the final verification sampled is covered by the digests at the points of D that the signing oracle sampled, at most $q_s$ | $q/2^{163}$ | `ROM.prEvent_coveredHit_le`, NUM2 |

The parts:

- **Generic coverage lemma** (`ROM/CoverageLemma.lean`). For the random oracle with owners, a class of points and a tag of their answers: the history is the list of tags at class points sampled by honest queries, and the candidates are the tags at class points sampled by non-honest queries. If the tag of a fresh answer has the law `draw` and `covered` is monotone in the history, the probability that a history of at most $n$ entries covers some candidate is at most $q$ times `ROM.avgCov draw covered n []`, the coverage of the ideal experiment with $n$ independent tags (`ROM.prEvent_coveredHit_le`). It is the case `keep := fun _ => true` of `ROM.prEvent_keptHit_le`, in which only the honest tags that satisfy `keep` enter the history ([regular keys](#regular-keys)). The proof is an expected-potential argument: the potential is the sum over the candidates of the probability that the history, extended to $n$ entries by independent draws, covers the candidate. A fresh honest sample leaves its expectation unchanged, and a fresh non-honest sample adds the ideal average of the extended history in expectation. The lemma has no hypothesis on the computation other than the query bound. The length of the history is part of the event.
- **Generic pair lemma** (`ROM/CoveragePairs.lean`). A fresh answer of a newer log entry hits an older linked entry with probability at most $\varepsilon$ per linked pair; the probability of a hit is at most $\varepsilon$ times a bound on the number of linked pairs of the final log. The three 160-bit and 512-bit events above are instances.
- **The ideal average** (`ROM/CoverageIdeal.lean`, `Bonsai/DigestUniform.lean`). The position and FORS indices of a uniform 64-byte digest are uniform (`Bonsai.prEvent_digestSig_eq`), and for uniform laws a rational bound on `Numerics.Num2.avgCoveredFraction` is a bound on the ideal coverage (`ROM.Coverage.avgCov₂_le_of_live`). With every position live, `ROM.avgCov` is at most $2^{-163}$ for $n \le 2^{28}$ (`ROM.Coverage.avgCov_digestDraw_le`).
- **The message-dependent calls** (`Bonsai/MsgCalls.lean`, for an arbitrary hash family; `ROM/CoverageCalls.lean` for the cache). Key generation and the honest structure evaluate no randomizer, I or D call, (`not_msg_keyGen`, `not_msg_structureOn`). A custody `sign` evaluates no message-dependent call other than the three calls of counter 0 (`msg_sign_custody`; `msg_sign` is the form for both key modes), and a cache that settles `sign` holds the points of those three (`ROM.Coverage.sign_cached`).
- **The log of the run** (`ROM/CoverageSide.lean`). `ROM.Coverage.SignInv` is an invariant of the signing oracle at the boundaries of signing queries: every message-dependent point that the signing oracle sampled belongs to a signed message; the point of I for a randomizer that the signing oracle sampled is logged by an honest owner or before the randomizer point; and the point of D for a digest I that the signing oracle sampled is logged by an honest owner or before the point of I. `ROM.Coverage.run_facts` proves it for every run of a custody key.

How the cases of the obligation are settled:

- Queries to D before or after the signatures that cover them need no case distinction: the potential of a candidate is the probability of coverage by the history extended to $n$ entries.
- Cached replies sample nothing, and the owner of a point is the owner of the query that sampled it.
- The point of D of a signing query was sampled by the signing oracle unless one of the first three events of the table occurs (`ROM.Coverage.signer_digest_honest`). The randomizer protects the point of I, with the message as the link between the two queries. It does not protect the point of D at cost $q/2^{160}$: a point of D does not contain the message, so every query to D would pair with every signing query. The 512-bit digest I protects the point of D.
- The point of D of the adversary's output was not sampled by the signing oracle unless two digests I collide (`ROM.Coverage.forged_digest_other`): its message is not a signed message.
- A signing query answered with `none` and a repeated message add no entry to the history that the bound does not count.

The conjunct `secretsHonest` of `ROM.CoveredWin` is not used. Every value of the event is read at a cached point.

## Regular keys

`ROM.coverageBound_regular` (`ROM/CoverageRegularBound.lean`) proves `ROM.CoverageBound .regular` with the bound

```math
\frac{45}{16} \cdot \frac{q}{2^{160}} + \frac{q}{2^{320}} + \frac{3\,(q + 2^{32} q_s)^2}{2^{513}} .
```

The last term is at most $2^{-189}$ for $q \le 2^{160}$ and $q_s \le 2^{21}$ (`ROM.Coverage.regularCoverEta_le`). The constant is $1/4$ for the covered digests, $1$ for the query keyed by SK.prf and $25/16$ for the guessed randomizers. `ROM.coverageBound_regular_sharp` has $q/(2^{160} - (q + 2^{32}))$ in place of $\tfrac{25}{16} \cdot q/2^{160}$; an assembly with a larger total constant is trivial at a smaller $q$ and gets a constant closer to 1 from it.

A win with a covered digest shows one of four events (`ROM.Coverage.regular_events_of_coveredWin`):

| Event | Bound | Lemma |
| --- | --- | --- |
| a query of the adversary or of the final verification is keyed by SK.prf | $q/2^{160} + q/2^{320}$ | `ROM.prEvent_prfQueried_le` |
| a digest I equals the first-stage input of an older point of D, or two digests I collide | $3(q + 2^{32} q_s)^2/2^{513}$ | `ROM.prEvent_pairHit_le` |
| without the first two events, the accepted point of D of a signed message was sampled by the adversary | $q/(2^{160} - (q + 2^{32}))$ | `ROM.Coverage.prEvent_badAt_le` |
| the digest at a point of D that the adversary or the final verification sampled is covered by the live digests that the signing oracle sampled, at most $q_s$ | $q/2^{162}$ | `ROM.prEvent_keptHit_le`, NUM2 |

- **History** (`ROM.prEvent_keptHit_le` in `ROM/CoverageLemma.lean`). An honest digest enters the history only if its position is live. A rejected digest leaves the history unchanged, and a live one is uniform on the $2^{23}$ live positions (PROB3), so the expected potential is constant under honest samples, however many candidates the signer tries. A signing query adds at most one live digest (`ROM.Coverage.length_liveHist_le`). The candidates of the adversary are uniform on all $2^{32}$ positions.
- **One search** (`ROM/CoverageRegularSearch.lean`, PROB1 in the random-oracle model). Let $L$ be the randomizers whose digest for the message is known and live, and let at most $\tau$ randomizers have a known first stage. A candidate is in $L$ with probability at most $|L|/2^{160}$. A candidate with an unknown first stage has a fresh digest, or the second event of the table occurs, and a fresh digest ends the search outside $L$ with probability $2^{-9}$. So the search ends in $L$ with probability at most $2^{9} |L| / (2^{160} - \tau)$ (`ROM.Coverage.prEvent_search_le`), with no dependence on the number of candidates.
- **All searches** (`ROM/CoverageRegularInv.lean`, `ROM/CoverageRegularGuess.lean`). The potential gives the weight $2^{9}/(2^{160} - \tau)$ to every live pair of an unsigned message. One step is one query of the adversary or one whole signing query. A query of the adversary adds at most one live pair, with probability at most $2^{-9}$. A signing query removes the pairs of its message and accepts one of them with at most their total weight. Here $\tau = q + 2^{32}$: the queries of the adversary and the candidates of the search itself.

The special cases:

- A known first stage whose digest is not yet known gives the candidate a fresh digest, which can only end the search outside $L$.
- A digest that becomes live makes one pair live, not several: two messages with one randomizer and one digest I are a collision of the first stage.
- A candidate that repeats an earlier one of the same search has a known digest that is not live.
- A second signing query for a message samples no message-dependent point: the cache settles its search (`ROM.Coverage.Settled`).
