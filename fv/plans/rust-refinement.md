# Rust: vectors and refinement

Part of the [formal verification plan](../PLAN.md). Read with: [layout.md](layout.md), [address-uniqueness.md](address-uniqueness.md).

## Test vectors

`Vectors.lean` generates `vectors/kat.json` from the executable specification:

- every honest case of both modes;
- rejection cases labeled with the first check that fails:
  - wrong lengths;
  - leading bit set, or wrong digit sum, in each layer;
  - a change in each signature field: R, each FORS secret, each path node, each counter, each chain value;
  - wrong message or wrong key;
- the accepted case `second-counter-in-layer-0`.

The Lean specification, the Python implementation and the Rust implementation must agree on every case. Optionally, `@[export]` makes Lean's `verify` callable from C, which a `cargo-fuzz` harness can use as a differential oracle.

## Refinement with Aeneas

Charon extracts the MIR of the crate. Aeneas translates it into pure Lean functions that return `ok v`, `fail` (panic or overflow) or `div`. Machine integers keep their widths, loops become recursive functions, and mutable borrows become pure functions.

**Verifier (milestone V).** The release statement, in `Surface/Statements.lean`, is:

```lean
theorem verify_refines (pk m sig) :
  bonsai.verify.verify pk m sig = .ok (Surface.Spec.verify pk m sig)
```

This equation holds for all inputs and also proves that the verifier never panics or overflows. It is proven compositionally with one `@[progress]` lemma per function.

Prerequisites:

- The specification is frozen.
- The verifier code is in a form Aeneas accepts: plain indexed loops in place of `array::from_fn`, `zip` and `chunks_exact_mut`, and no closure argument to `fold_path`.
- The `blake2` crate is opaque. The one axiom of `Refinement/` states that its one-shot and incremental use equal `Surface/Blake2.lean`. ENC3 discharges the incremental form.

The trusted base is:

- the Lean kernel;
- Charon and Aeneas;
- rustc and LLVM;
- the `blake2` axiom (backed by the RFC 7693 vectors);
- the agreement of `Surface/Spec` with `docs/spec.md` (backed by review and the Python implementation).

**Signer invariants (RB-SIGN).** Verifiers accept any qualifying counter. They accept the vector `second-counter-in-layer-0`, so a perfect verifier proof says nothing about the smallest-counter rule. The signer obligations, in order:

1. In Lean: OTS1 and OTS2 for `Surface.Spec.sign` (milestone 3).
2. In Rust: the counter search returns the smallest qualifying counter, and each one-time key's signed node is computed as in OTS1. These are refinement lemmas for the counter-search and node-computation functions, which are small and fixed-size.
3. The full signer, including `sum_of_digits` (masks and popcount) equal to the digit sum of `digits_from_words`, and determinism.

**Exhaustion.** The specification's `sign` returns `none` when a counter search is exhausted ([hypotheses on signers and game semantics](assumptions.md#hypotheses-on-signers-and-game-semantics)). The Rust signer panics instead: `unreachable!("randomizer counter exhausted")` and `.expect("one-time counter exhausted")` in `src/sign.rs`. The signer refinement statement says this exactly:

- Rust returns σ if and only if the specification returns `some σ`;
- Rust panics if and only if the specification returns `none`.

## Alternatives

| Tool | Specification language | Result | Fit | Decision |
| --- | --- | --- | --- | --- |
| Aeneas | Lean | Lean model of MIR equal to the specification, for all inputs | safe, `no_std`, fixed-size verifier; used for SymCrypt ML-KEM and SHA-3 | primary |
| hax | F* (stable); Lean (experimental; the recommended Lean backend runs Charon and Aeneas) | same as Aeneas, or F* refinement | its Lean path is Aeneas; its F* path needs a second prover and a second specification | not used |
| Verus | Verus (Rust syntax), SMT | panic freedom, functional contracts | fast iteration, but the specification lives outside Lean | not used |
| SAW with crucible-mir | Cryptol | bit-precise equivalence for fixed sizes | suits fixed-length inputs; needs a Cryptol specification | not used |
| Kani | Rust harnesses | bounded model checking: panic freedom, bounded equivalence | cheap; no Lean link | complement, now |

Kani covers panic freedom of small functions such as `hash::bits` until the Aeneas proof lands. The Ledger firmware is covered only by vectors and emulator runs.
