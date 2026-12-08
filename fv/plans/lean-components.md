# Lean components that are not routine

Part of the [formal verification plan](../PLAN.md). Read with: [layout.md](layout.md).

1. **Oracle infrastructure from VCVio.** Caching, logging and counting handlers, and the program logic for game hops. Whether VCVio has a generic identical-until-bad lemma is not yet confirmed ([open items](open-items.md)). If it does not, it is the first lemma to write.
2. **Decoder for domain separation (ENC2, R1).** `decode : Bytes → Option Call` with `decode (encode c) = some c` for every role. Injectivity across roles follows without pairwise case analysis.
3. **Ghost-instrumented games.** Events refer to honest values and to whether each one is hidden. The games run the specification with a logging handler that records this information. A projection lemma shows that the log does not change the distribution of outputs.
4. **Hidden freshness (R2).** Program equivalences that swap independent samplings, and an up-to-bad lemma. Game hops are stated as $\Pr[G_i] \le \Pr[G_{i+1}] + \varepsilon$, because subtraction in `ENNReal` is truncated.
5. **Adaptive coverage (B3).** An expectation over histories inside an oracle computation, with monotonicity of coverage in the history.
6. **Extraction over traces.** `Surface/Spec/Trace.lean` returns every oracle call of a verification. The extraction lemmas compare the forged trace with the honest one and find the first divergence below the root.
7. **Certified numerics (NUM2, NUM3).**
   - **ITSR:** factorial-moment bounds and their Poisson counterparts as exact rationals, finished by `norm_num`. Powers like $(1 - 2^{-23})^{2^{21}}$ are bounded analytically, not expanded.
   - **Slice cardinality:** $\lvert S_{53,8,232} \rvert$ is an exact dynamic program over GMP-backed `Nat`, checked by kernel reduction.
8. **Trusted base of decision procedures.** `native_decide` and `bv_decide` add `Lean.ofReduceBool` to a theorem's axioms. The release check of [CI](review-guide.md#ci) rejects them in a release theorem's dependencies. The BLAKE2 RFC vectors run by `#eval` and are not proofs.
9. **Compositional finish only.**
   - two-stage adversaries whose first stage commits to tweaks;
   - hybrid arguments indexed by chain position;
   - reductions as adversary transformers, with lemmas on their query counts.
10. **Roadmap report.** An attribute `@[roadmap "ID"]` and a command that walks the constants used by each tagged proof until it reaches other tagged constants, and prints the edges (advisory, [CI](review-guide.md#ci)).
