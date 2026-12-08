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

**Verifier (milestone V).** The package `Refinement/` ([README](../Refinement/README.md)) holds the Lean model of the verifier that Aeneas generates, `zpq_blake2_160.verify.verify : Slice U8 → Slice U8 → Slice U8 → Result Bool`. The release statement is the `def` `Refinement.VerifyRefines` in `Refinement/Refinement/Statement.lean`, and `Refinement/Refinement/Verify.lean` proves it [**proven**]:

```lean
def VerifyRefines : Prop :=
  ∀ pk m sig : Slice U8,
    zpq_blake2_160.verify.verify pk m sig =
      Result.ok (Surface.Spec.Concrete.verify (ofSlice pk) (ofSlice m) (ofSlice sig))

theorem verify_refines : VerifyRefines
```

`ofSlice` (`Refinement/Refinement/Bytes.lean`) reads an Aeneas `Slice U8` as the specification's byte string. The equation holds for all inputs and also proves that the verifier never panics, overflows or diverges. Its axioms are `propext`, `Classical.choice` and `Quot.sound`, and `Refinement/Refinement/Audit.lean` checks them at build time ([CI](review-guide.md#ci)).

The proof is compositional: one `@[step]` lemma per extracted function and per loop, in `Hash.lean`, `Wots.lean`, `Fors.lean` and `Verify.lean`, each stating that the function returns `ok` of the matching `Surface.Spec` function on the converted arguments; `Convert.lean` holds the conversions and the lemmas about the specification alone. The [README](../Refinement/README.md#the-refinement-theorem) maps each Rust function to its lemma. Two lemmas have a precondition that exists only because Aeneas bounds a slice's length by `usize::MAX`, not by anything smaller: `bits_spec` assumes `start + count ≤ Usize.max` and `fold_path_loop_spec` assumes `path.length + 20 ≤ Usize.max`, so that the checked additions `start + count` and `offset + N` cannot overflow. Their callers discharge them from the fixed lengths of the slices they pass. The proofs do not use `bv_tac`, which closes goals with `bv_decide` and so adds an axiom; the bit operations are proven on natural numbers.

Prerequisites:

- The specification is frozen.
- The verifier's call graph avoids the constructs that Aeneas translates only into axioms or not at all ([source constraints](../Refinement/README.md#the-verifiers-source-constraints)):
  - calls into `blake2`, `digest`, `typenum` or `generic-array` outside `src/primitive.rs`;
  - `Iterator::fold`, `sum`, `zip` and `enumerate`, `RangeFrom`, `iter_mut`, `chunks_exact`, `chunks_exact_mut` and `array::IntoIter`;
  - a closure that captures `&mut` passed to a combinator such as `bool::then`;
  - a borrowed subslice of an argument kept live across a loop, and an array of borrowed slices built in a function that also contains a loop;
  - comparison of an array with a slice.

  `array::from_fn`, `impl Fn` arguments such as the one of `fold_path`, `let … else` and `for` over integer ranges translate. Indexed loops in their place are a choice that keeps proofs simple.
- The BLAKE2 boundary `src/primitive.rs` holds every BLAKE2 call of the verifier: the seeded tree hashes `Seeded::{new, short, long}` and the one-shot `blake2b_512` and `blake2s_256`. Aeneas leaves it opaque. `Refinement/Extracted/FunsExternal.lean` defines each of its functions as the `Surface/Blake2.lean` function of the bytes the Rust function hashes: `short` and `long` are the one-shot hash of the public seed padded to one block followed by the address and the nodes. These definitions replace an axiom. ENC3 discharges the incremental form for `Surface/Blake2.lean`.

The trusted base is:

- the Lean kernel, with `propext`, `Classical.choice` and `Quot.sound`;
- the Aeneas Lean library's models of the `core` items the verifier uses;
- Charon and Aeneas;
- rustc and LLVM;
- the boundary definitions of `FunsExternal.lean` (backed by the RFC 7693 vectors, the crate's tests of the seeded hashes against one-shot BLAKE2, and the generated verifier accepting the signatures in `vectors/`);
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
