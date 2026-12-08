# Side channels

Part of the [formal verification plan](../PLAN.md). Read with: [lemmas.md](lemmas.md) (PROB1).

The verifier processes only public data: public key, message and signature. Only the signer needs timing analysis.

- **Algorithm level (Lean).** Run the specification in a trace monad that records hash calls, branch decisions and memory indices. Prove that the trace of `sign` depends only on the signature and the number of rejected randomizer candidates. PROB1 shows that in the random-oracle experiment the rejection count is independent of the accepted randomizer.
- **Implementation level.**
  - Run the signer under valgrind memcheck in CI with the secret key bytes marked undefined.
  - Add dudect-style statistical tests.
  - Lean and Aeneas models remove timing, so this level needs separate tools.
- **Not covered.** Power analysis and fault injection on the device (see `docs/security.md`), and zeroization (`tests/zeroize.rs`).
