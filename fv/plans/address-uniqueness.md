# Address uniqueness in the implementation

Part of the [formal verification plan](../PLAN.md). Read with: [rust-refinement.md](rust-refinement.md), [lemmas.md](lemmas.md) (ENC, OTS).

The security proof rests on address uniqueness: within one key, every hash call uses its own tweak (D4, O1). In the specification this is ENC1, ENC2, ENC4 and R5. In the implementation it holds only if the Rust code builds the addresses the specification builds. Three facts decide how much assurance each part of the code needs:

- **Verifier addresses are proven.** The refinement theorem of [refinement with Aeneas](rust-refinement.md#refinement-with-aeneas) covers every address the verifier computes, for all inputs.
- **The vectors cover the signer only partly.** An honest signer that computes a wrong address at a verified position produces a signature that fails verification, so the vectors catch it. But only at the positions, layers and indices the vectors happen to use.
- **Some addresses are never verified.** The verifier never recomputes three kinds of address:
  - secret derivation (types 5 and 6);
  - derived siblings;
  - tree nodes off the authentication path.

  A signer bug that gives two FORS secrets the same address produces valid signatures that reuse secrets, and no verifier or vector can detect it. For example, an error in `first + leaf` in `fors_secret` in `src/sign.rs`.

So the signer and key generation need their own checks. Until the signer refinement of [refinement with Aeneas](rust-refinement.md#refinement-with-aeneas) exists, these are the checks:

| ID | Check | What it establishes | Tool | Status |
| --- | --- | --- | --- | --- |
| A1 | Injectivity of each address helper on the fields it encodes:<ul><li>`Position::address` on (layer, tree, kind, words);</li><li>`tree_node` on (layer, tree, height, index), since it ignores the leaf;</li><li>`fors_node` on (layer, tree, leaf, height, index);</li><li>`Position::new` on (layer, index), as a round trip.</li></ul> | ENC1 for the Rust encoder, for all inputs | Kani harnesses in `src/uniqueness.rs` under `cfg(kani)`: `address_is_injective`, `tree_node_is_injective`, `tree_node_ignores_the_leaf`, `fors_node_is_injective`, `position_round_trips`. The functions are straight-line, so the proofs are exhaustive. Unit tests of the same properties on edge values and a deterministic sample run in every test build. | done; Kani 0.68 verifies the five harnesses, and the job `kani` of `.github/workflows/ci.yml` runs them ([CI](review-guide.md#ci)) |
| A2 | An address log. In test builds, the trace hooks of `src/trace.rs` and hooks in `src/sign.rs` report every hash call of a key to the log of `src/log.rs`: F, H, T, the digit hash (with every try of the counter search), the digest stages I and D, the parameter hash, and the three keyed derivations (SK.seed and SK.prf, the randomizer, derived siblings). `Log::record` collects the calls of the calling thread, and `Log::check` checks the five invariants below. The tests in `src/uniqueness.rs` run key generation and signatures, with verification of each. | R5, OTS1, OTS2 and ENC2 on every call of the run, including secret derivation and derived siblings | Rust test (`cfg(test)`, no cargo feature); regular mode by default, custody as `#[ignore]`d tests (about 30 s and 7 GB, one worker thread) | done; no invariant fails |
| A3 | Position coverage. The test-only entry point `SigningKey::sign_digest` signs at a chosen digest, and A2 runs at the edge cases: J = 0, J = 2^32 − 1, bit 31 set (custody), each pruning boundary, the first and last leaf of every layer and FORS tree, and a sweep over positions, FORS leaves and messages derived deterministically from BLAKE2b. | A2 at the indices where shift and mask bugs appear | Rust test, no new dependency | done |
| A4 | Differential address log. `Log::transcribing` passes every call of the A2 log to a transcript as the point it evaluates: the primitive, its key and its exact input. The tests of `src/uniqueness/differential.rs` run the executable `tracedump` (`fv/TraceDump.lean`), which prints every call of `keyGen` and `sign` at BLAKE2 under `Hashes.logging`, and compare the two lists of calls for the same key and signatures ([the comparison](#the-comparison-of-a4)). Each signature must also equal the dump's byte for byte and verify, and the A2 checks run on the same log. Inputs: a regular key with six messages; the eight regular edge positions of A3, each with its edge FORS leaves; a custody key with one message and the positions $2^{31}$, $2^{31} - 1$ and $2^{32} - 1$. | the Rust signer's calls equal the specification's on every compared run, so ENC4 and the other address facts of the specification transfer to them | Rust tests (`cfg(test)`, `#[ignore]`d, the dump named by `BONSAI_TRACEDUMP`) and the Lean executable `tracedump` | done; no difference. The two regular tests compare 2.56 and 3.46 million calls in order in 8 s and 11 s, and the Lean build job of `fv.yml` runs them. The custody test compares 140 million calls in about 6 minutes and 3.5 GB, and runs locally |

The five invariants of A2:

- **One payload per point.** For F, H and T, a repeated (oracle, address) always carries the same payload. Recomputing a node is allowed; reusing an address for a different input is not.
- **One point per node.** Every node that F, H, T or the digit hash takes enters exactly one (oracle, address), and every secret address (types 5 and 6) hashes one secret seed, which enters nothing else. The first invariant cannot see two distinct calls of the specification that the signer gave one address with the same input, such as two FORS secrets: that is indistinguishable from a recomputation. Their equal outputs then enter two addresses, which this invariant rejects.
- **One signed node per one-time key.** For the digit hash, each address carries one signed node across all signatures. Only the counter varies.
- **One counter per one-time key.** Each counter search tries counters from zero upward and stops at the first that qualifies, every search at one address stops at the same counter, and verification evaluates that counter there.
- **One length per role.** Each role has the input length that spec section 3 gives it: 106 bytes for F, 86 for the digit hash, 126 for H, 510 for T at type 4 and 1,210 at type 1, 128 for D, and for I and the randomizer a fixed length plus the length of the message. The BLAKE2s-256 roles therefore have pairwise different lengths, and no two BLAKE2b calls of different roles hash the same input under the same key.

Mutation testing checks the invariants: three address bugs that no verifier detects (`fors_secret` without `first`, `wots_secret` without the chain, the derived-sibling address without the tree) pass the first four invariants and fail "one point per node", and all nine injected bugs are caught.

A2 and A3 need only the Rust crate. A4 needs the Lean executable `tracedump`: `lake build tracedump` in `fv/`, then `BONSAI_TRACEDUMP=fv/.lake/build/bin/tracedump cargo test --lib differential -- --ignored`.

## The comparison of A4

`tracedump MODE K S OP…` runs `Surface.Spec.keyGen`, then each operation: `sign:M` runs `Surface.Spec.sign` on the message `M`, and `at:R:J:I` runs `signAt`, the body of `signDetail` after the randomizer search, at position `J` with FORS indices `I` and randomizer `R`, as the Rust test-only `SigningKey::sign_digest` does. Each operation runs under `Hashes.logging` of `Surface/Spec/Trace.lean`, or, with `--stream`, under an instance that writes each call as it happens, since a custody top tree is about 28 million calls. A call is one line: the constructor of `Point`, the key if any, and the input in hexadecimal.

The comparison reads the dump as the Rust calls arrive. It is exact up to two differences, which it accounts for:

- **Hypertree parents.** Rust builds each tree of the hypertree level by level: all its leaves, then the parents of each height. The specification's `subtree` builds the left subtree, the right subtree, then the parent. So H at address type 2 is compared as a multiset per operation. Every other call is compared in order, including the leaves, the derived siblings and every FORS call: the Rust FORS tree is streamed leaf by leaf, which is the specification's order.
- **The top tree in every signature.** Rust keeps the top tree from key generation, and the specification's `xmssSign` rebuilds it in the top layer of every signature. So each signature of the specification ends with the calls of key generation after the three of `deriveSeeds`, in the same order, and its parents include the top tree's once more.

Key generation runs on one thread, as in A2, since the log records only the calling thread. The hooks of `src/trace.rs` give F, H and T as the public seed, the address and the nodes, and the transcript builds their input from these; the test `cached_seed_matches_full_blake2_inputs` of `src/tests.rs` checks that the seeded hash states take the same bytes as one-shot BLAKE2.

Mutation testing checks the comparison: `fors_secret` without `first`, `wots_secret` without the chain, the derived-sibling address without the tree, a randomizer search from counter 1 (its signatures are valid) and swapped parent indices at height 3 each fail at the first call that differs.
