# Shared budget (research target)

Part of the [formal verification plan](../PLAN.md). Read with: [proof-direct.md](proof-direct.md), [proof-coverage.md](proof-coverage.md).

## Accounting

The shared-budget finish bounds the union of all events of [the game sequence](proof-direct.md#the-game-sequence) instead of their sum, charging each oracle query once:

- R1 and R5 map each query to at most one honest target, so one query can trigger at most one event.
- R3, the first-hit lemma, bounds the probability that some query triggers an event by the sum over queries of the expected conditional probability, given the history, that this query triggers one.
- R4 gives the per-query bounds:
  - up to $2 \cdot 2^{-160}$ at points with a hidden honest input;
  - $2^{-160}$ at other points;
  - for queries to D, the coverage bound of [FORS coverage](proof-coverage.md) in expectation.

The result would be $c = 2$. The obligation is R3 and R4 under one shared budget, with the adaptive coverage argument of [FORS coverage](proof-coverage.md) inside the same accounting.

## Generic-attack estimate (provisional)

The image of a uniform input under a random function has on average two preimages, so inverting a revealed chain value one step costs about $2^{159}$ queries.

With one chain value inverted, a forger could sign a node of its own with that one-time key: a FORS public key or a subtree root it built itself. It needs a digit-hash output equal to a vector with one digit lowered and another raised. There are at most 52 such vectors, all with digit sum 232, so finding one costs about $2^{160}/52 \approx 2^{154.3}$ queries.

This suggests a cost of about $2^{159.1}$, and so that $c < 2$ is out of reach for 20-byte nodes. It is an estimate of two steps, not a worked-out forgery on a fresh message. It stays provisional until the whole attack, including the fresh-message step, is written down ([open items](open-items.md)).
