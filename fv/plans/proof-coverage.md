# FORS coverage: arithmetic and adaptivity

Part of the [formal verification plan](../PLAN.md). Read with: [proof-direct.md](proof-direct.md) (the game sequence), [lemmas.md](lemmas.md) (PROB, NUM, B3).

The coverage bound has two parts with different proofs.

**NUM2 (arithmetic).** In the ideal signing experiment, signatures land at independent uniform positions and indices. Consider a candidate position that $X$ signatures have reached. At most $X^{18}$ of the $2^{180}$ FORS index tuples are covered, so the covered fraction is at most $X^{18}/2^{180}$. Bounding $\mathbb{E}[X^{18}]$ through factorial moments and the corresponding Poisson moments gives about:

- $2^{-162.7}$ for regular keys at $2^{21}$ signatures, including the live-position factor $2^{-9}$;
- $2^{-163.5}$ for custody keys at $2^{28}$.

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
