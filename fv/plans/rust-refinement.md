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
- The call graph of every extracted root avoids the constructs that Aeneas translates only into axioms or not at all ([source constraints](../Refinement/README.md#source-constraints)):
  - calls into `blake2`, `digest`, `typenum` or `generic-array` outside `src/primitive.rs`;
  - `Iterator::fold`, `sum`, `zip` and `enumerate`, `RangeFrom`, `iter_mut`, `chunks_exact`, `chunks_exact_mut` and `array::IntoIter`;
  - a closure that captures `&mut` passed to a combinator such as `bool::then`;
  - a borrowed subslice of an argument kept live across a loop, and an array of borrowed slices built in a function that also contains a loop;
  - comparison of an array with a slice.

  `array::from_fn`, `impl Fn` arguments such as the one of `fold_path`, `let … else` and `for` over integer ranges translate. Indexed loops in their place are a choice that keeps proofs simple.
- The BLAKE2 boundary `src/primitive.rs` holds every BLAKE2 call of the verifier: the seeded tree hashes `Seeded::{new, short, long}` and the one-shot `blake2b_512` and `blake2s_256`. Aeneas leaves it opaque. `Refinement/Extracted/FunsExternal.lean` defines each of its functions as the `Surface/Blake2.lean` function of the bytes the Rust function hashes: `short` and `long` are the one-shot hash of the public seed padded to one block followed by the address and the nodes. These definitions replace an axiom. ENC3 discharges the incremental form for `Surface/Blake2.lean`.

The trusted base is:

- the Lean kernel, with `propext`, `Classical.choice` and `Quot.sound`;
- the Aeneas Lean library's models of the `core` and `alloc` items the extracted functions use;
- Charon and Aeneas;
- rustc and LLVM;
- the boundary definitions of `FunsExternal.lean`, including the wipe of a secret and the seed derivation's keyed BLAKE2b of the signer (backed by the RFC 7693 vectors, the crate's tests of the seeded hashes against one-shot BLAKE2, and the generated verifier accepting the signatures in `vectors/`);
- the agreement of `Surface/Spec` with `docs/spec.md` (backed by review and the Python implementation).

**Signer invariants (RB-SIGN).** Verifiers accept any qualifying counter. They accept the vector `second-counter-in-layer-0`, so a perfect verifier proof says nothing about the smallest-counter rule. The signer obligations, in order:

1. In Lean: OTS1 and OTS2 for `Surface.Spec.sign` (milestone 3). [**proven**: `Bonsai/Ots.lean`]
2. In Rust: the counter search returns the smallest qualifying counter, and each one-time key's signed node is computed as in OTS1. [**proven**, below]
3. The full signer: `SigningKey::sign` computes `Surface.Spec.sign`, with the exhaustion semantics below. [**proven** from the 40-byte secret to the signature bytes: `Refinement.signer_refines` for `sign::key_gen`, which generates the key of `SigningKey::build`, and `sign::sign_honest`, which writes the signature of `SigningKey::sign`; `Refinement.leaf_chunks_refine` for the leaves that the threads of a custody build fill; below]

The extraction of the verifier also translates two roots of the signer, each with every function it calls ([README](../Refinement/README.md#regenerating-extracted)): `sign::sign_honest`, the function that writes the signature of `SigningKey::sign`, and `sign::key_gen`, the function that generates the key of `SigningKey::build` from the 40-byte secret. `SigningKey::sign` runs `sign_honest` on a wiped heap buffer and a wiped slot for secrets, and `SigningKey::build` runs `key_gen` on its input and three wiped slots; these two shells stay outside the extraction. The signer's source keeps the [source constraints](../Refinement/README.md#source-constraints) on these call graphs:

- The boundary `src/primitive.rs` has five more items. `primitive::Prefixed` is the BLAKE2s-256 state after the digit-hash input before the counter, which the counter search continues with each counter; the Lean definition of `Prefixed::finish` is BLAKE2s-256 of the prefix followed by the suffix. `primitive::keyed_blake2b_512` is BLAKE2b-512 with a 20-byte key, for the derived siblings. `primitive::KeyedPrefix` is the keyed BLAKE2b state after the public seed, the message label and the message, which the randomizer search continues with each counter. `primitive::keyed_blake2b_512_into` is BLAKE2b-512 with the 40-byte secret as key, of a label followed by parts, written into a slot of the caller, for the seed derivation. `primitive::wipe` overwrites a byte array with zero bytes through `zeroize`; its Lean definition is the zero array.
- `wots::first_counter` is one loop over the counters 0 to $2^{32} - 1$ with the rule as a closure, and `wots::smallest_counter` calls it with the rule of an honest signer. `sign_found` takes the rule of a layer as the trait `CounterRule`: `sign_honest` passes `Honest`, which calls `smallest_counter`, and test builds pass `Bent` with other rules (`sign_with`).
- `sign_found` writes the signature into a `[u8; SIGNATURE_BYTES]` at offsets, and `write_path` writes an authentication path from the levels of a tree. `PRUNED_POSITION_BITS` is written out and compared with the value computed from the heights.
- `wots::sum_of_digits` reads the masks from the written-out constant `DIGIT_BIT_MASKS`, which a constant assertion compares with `digit_bit_masks`, and counts bits with `wots::count_ones`, the steps of the population count. The compiler emits the same code for them as for `u32::count_ones`.
- A secret is written into a slot of the caller, a wiped buffer or the signature buffer, so the extracted functions do not use `Zeroizing`. `key_gen` wipes the secret and the tag before it makes the key, and the seeds before it builds the top tree, with `primitive::wipe`; `SigningKey::build` holds the secret and the slots in `SecretInput` and `Zeroizing`, which wipe them again when it returns or unwinds.
- `sign::tree` is generic in the clock `trace::Laps`. The untraced signer passes `trace::Untimed`, whose laps read zero, and a traced call passes `trace::Stopwatch`.
- `derive_secrets` writes SK.seed and SK.prf into slots of the caller through a slot for the tag, and hashes `PUBLISHED_PARAMETER_BLOCK`, the written-out parameter block that a constant assertion compares with the built `PARAMETER_BLOCK`.
- `key_gen` derives the seeds, wipes the secret and the tag, makes the key with `with_seeds`, wipes the seeds, and builds the top tree with `prepare_top`, which keeps its levels and writes its root to the public key. The `Drop` impl of `SigningKey` is opaque in the extraction; no extracted function calls it.

`Refinement/Refinement/SignerStatement.lean` states three properties for step 2, and `Refinement/Refinement/Audit.lean` checks each theorem as it checks `verify_refines` [**proven**]:

- `counter_refines : CounterRefines` (OTS2, `Search.lean`). For every public seed, position with a layer below 3 and signed node, `wots::smallest_counter` returns the counter and the digits of `otsCounter Hashes.blake2`, and it fails with the assertion "one-time counter exhausted" when `otsCounter` returns `none`.
- `digit_sum_refines : DigitSumRefines` (`Search.lean`). For every five words, `wots::sum_of_digits` returns the sum of `digits`, and `wots::digits_from_words` returns `digits`, of the 20 bytes that the words hold.
- `signed_node_refines : SignedNodeRefines` (OTS1, `SignedNode.lean`). For every signing key whose hashes are `Hashes::new` of its public seed: `sign::fors_sign` returns `signedNode` at `position 0 digest.index`, for every digest with FORS indices below 1024; and the root of the levels that `sign::tree` returns for a position `key` of layer 0 or 1 is `signedNode` at `position (key.layer + 1) key.tree`, for every clock whose laps return.

`node`, `u32`, `positionOf` and `seedsOf` of `Refinement/Refinement/Values.lean` read the Rust values as values of the specification. The three theorems depend on `propext`, `Classical.choice` and `Quot.sound`. The [README](../Refinement/README.md#the-signer-theorems) has the statements and maps each Rust function to its lemma.

The three theorems cover the functions that compute the counter and the signed node. `sign_refines` (step 3) covers their use in `sign_found`: it passes the node of `fors_sign`, or the root of `tree`, to `smallest_counter` at the position of the next one-time key, and it writes the counter and the digits that `smallest_counter` returns.

For step 3, `SignerStatement.lean` states `SignRefines`, `SignEncodes`, `KeyBuildRefines`, `KeyGenRefines`, `SignerRefines` and `LeafChunksRefine`, and `Audit.lean` checks their theorems with the same gate [**proven**] ([README](../Refinement/README.md#the-full-signer)):

- `sign_refines : SignRefines` (`Sign.lean`). For every signing key that satisfies `KeyBuilt`, every message and every content of the buffers, `sign::sign_honest` returns bytes whose `Signature.decode` is the signature of `Surface.Spec.Concrete.sign` for the key `secretKeyOf signer`, and it fails an assertion when the specification returns `none`. `KeyBuilt` says what `SigningKey::build` establishes: the hashes are `Hashes::new` of the public seed, the public key starts with it, and the field `top` holds the levels of `sign::tree` for the top tree.
- `sign_encodes : SignEncodes` (`Encode.lean`). If the specification returns the signature σ, the bytes that `sign::sign_honest` returns are `Signature.encode σ`. It follows from `sign_refines`: a byte string that decodes to a signature is the encoding of that signature (`encode_of_decode`).
- `key_build_refines : KeyBuildRefines` (`KeyBuild.lean`). For every mode, pair of seeds, public seed and number of workers, `sign::with_seeds` and then `sign::prepare_top` return a key that satisfies `KeyBuilt`. If the seeds are those of `deriveSeeds` for a secret `K`, `secretKeyOf` of this key is `Surface.Spec.Concrete.keyGen K` for the public seed and the mode.
- `key_gen_refines : KeyGenRefines` (`KeyGen.lean`). For every mode, 40-byte secret, public seed, number of workers and content of the three slots, `sign::key_gen` returns a key that satisfies `KeyBuilt`, whose `secretKeyOf` is `Surface.Spec.Concrete.keyGen` of the secret (`secretOf`), the public seed and the mode, and whose 40 public-key bytes are the encoding of that key's public key; the secret and the three slots it returns are zero bytes.
- `signer_refines : SignerRefines` (`KeyGen.lean`). For every such input, every message and every content of the signature buffers, `sign::sign_honest` on the key of `sign::key_gen` returns `Signature.encode σ` when `Surface.Spec.Concrete.sign` of the key of `keyGen` and the message returns σ, and fails an assertion when it returns `none`.
- `leaf_chunks_refine : LeafChunksRefine` (`LeafChunks.lean`). For every key whose hashes are `Hashes::new` of its public seed, position with a layer below 3, content of the leaves and chunk size, `SigningKey::fill_leaves` on chunk `i` of `chunks_mut(size)` at offset `i * size` returns, and the chunks it returns together are the leaves of `fill_leaves` on all of them at offset 0.

The six theorems depend on `propext`, `Classical.choice` and `Quot.sound`. The proof of `sign_refines` has a lemma for each part of a signature:

- `randomizer_spec` (`Randomizer.lean`): `SigningKey::randomizer` returns the randomizer and the digest of `findRandomizer`, and it fails with the assertion of the last counter when `findRandomizer` returns `none`;
- `fors_sign_spec` (`SignFors.lean`): `sign::fors_sign` writes, for each tree, the secret of the opened leaf and its ten siblings;
- `wots_sign_spec` (`SignBytes.lean`): `sign::wots_sign` writes `be32` of the counter and each chain value at its digit;
- `tree_spec` (`Tree.lean`) and `write_path_spec` (`Paths.lean`): `sign::tree` returns every level of the tree, and `sign::write_path` writes the path of `prunedSubtree` for a built leaf and returns the root;
- `sign_found_layer` and `sign_found_loop_spec` (`SignLayers.lean`): one iteration of the loop of `sign_found` writes `XmssSig.read` of the layer of `xmssSign` at the offset of the layer and continues with its root, or fails the assertion of the counter search when `xmssSign` returns `none`; the three iterations write the three layers of `signDetail`;
- `sign_found_spec` (`Sign.lean`): the buffer that `sign_found` returns decodes to the signature with the randomizer, the FORS proofs of `forsSign` and these layers.

Three facts about the shells around the extracted functions are read from `src/sign.rs` and are not theorems:

- `SigningKey::build` calls `key_gen` with its mode, its input (held in `SecretInput`, which wipes it on drop), its public seed, the number of workers and the clock that its two closures return, and three zeroed `Zeroizing` slots, and returns the result. `SigningKey::from_seed` passes `default_workers` and `Untimed`.
- `SigningKey::sign` passes the key, the message and a zeroed buffer and slot to `sign_honest` (`sign_buffered`) and returns the buffer.
- With the `std` feature and more than one worker, `SigningKey::leaves` runs, for every chunk `i` of `chunks_mut(chunk_size)`, `fill_leaves(key, i * chunk_size, chunk)` on a thread of `std::thread::scope`, which returns once every thread has. `chunk_size` is positive because the leaves are a power of two in number. `LeafChunksRefine` proves that the chunks then hold the leaves of `fill_leaves(key, 0, &mut leaves)`, the model's one-thread loop.

The differential address log A4 ([address uniqueness in the implementation](address-uniqueness.md)) compares every hash call of key generation and signing in Rust with the specification's on the tested keys, including the calls of `derive_secrets`.

**Exhaustion.** The specification's `sign` returns `none` when a counter search is exhausted ([hypotheses on signers and game semantics](assumptions.md#hypotheses-on-signers-and-game-semantics)). The Rust signer panics instead: `unreachable!("randomizer counter exhausted")` in `src/sign.rs` and `assert!(counter < u32::MAX, "one-time counter exhausted")` in `wots::first_counter`. `CounterRefines` says this exactly for a one-time counter: the model of `wots::smallest_counter` fails with that assertion if and only if `otsCounter` returns `none`. `randomizer_spec` says it for the randomizer search, whose `unreachable!` is a failed assertion in the model. `SignRefines` (step 3) says it for `sign_honest`:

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
