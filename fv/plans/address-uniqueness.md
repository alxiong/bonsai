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
| A1 | Injectivity of each address helper on the fields it encodes:<ul><li>`Position::address` on (layer, tree, kind, words);</li><li>`tree_node` on (layer, tree, height, index), since it ignores the leaf;</li><li>`fors_node` on (layer, tree, leaf, height, index);</li><li>`Position::new` on (layer, index), as a round trip.</li></ul> | ENC1 for the Rust encoder, for all inputs | Kani harnesses in `src/uniqueness.rs` under `cfg(kani)`: `address_is_injective`, `tree_node_is_injective`, `tree_node_ignores_the_leaf`, `fors_node_is_injective`, `position_round_trips`. The functions are straight-line, so the proofs are exhaustive. Unit tests of the same properties on edge values and a deterministic sample run in every test build. | done; Kani 0.68 verifies the five harnesses; Kani is not run in CI |
| A2 | An address log. In test builds, the trace hooks of `src/trace.rs` and hooks in `src/sign.rs` report every hash call of a key to the log of `src/log.rs`: F, H, T, the digit hash (with every try of the counter search), the digest stages I and D, the parameter hash, and the three keyed derivations (SK.seed and SK.prf, the randomizer, derived siblings). `Log::record` collects the calls of the calling thread, and `Log::check` checks the five invariants below. The tests in `src/uniqueness.rs` run key generation and signatures, with verification of each. | R5, OTS1, OTS2 and ENC2 on every call of the run, including secret derivation and derived siblings | Rust test (`cfg(test)`, no cargo feature); regular mode by default, custody as `#[ignore]`d tests (about 30 s and 7 GB, one worker thread) | done; no invariant fails |
| A3 | Position coverage. The test-only entry point `SigningKey::sign_digest` signs at a chosen digest, and A2 runs at the edge cases: J = 0, J = 2^32 − 1, bit 31 set (custody), each pruning boundary, the first and last leaf of every layer and FORS tree, and a sweep over positions, FORS leaves and messages derived deterministically from BLAKE2b. | A2 at the indices where shift and mask bugs appear | Rust test, no new dependency | done |
| A4 | Differential address log. The log of A2 is compared, call by call, with the log that `Surface/Spec/Trace.lean` produces for the same key and message, and before that with the Python implementation. | the Rust signer's calls equal the specification's on every sampled run, so ENC4 transfers to them | proptest, or cargo-fuzz over (seed, message) | not started |

The five invariants of A2:

- **One payload per point.** For F, H and T, a repeated (oracle, address) always carries the same payload. Recomputing a node is allowed; reusing an address for a different input is not.
- **One point per node.** Every node that F, H, T or the digit hash takes enters exactly one (oracle, address), and every secret address (types 5 and 6) hashes one secret seed, which enters nothing else. The first invariant cannot see two distinct calls of the specification that the signer gave one address with the same input, such as two FORS secrets: that is indistinguishable from a recomputation. Their equal outputs then enter two addresses, which this invariant rejects.
- **One signed node per one-time key.** For the digit hash, each address carries one signed node across all signatures. Only the counter varies.
- **One counter per one-time key.** Each counter search tries counters from zero upward and stops at the first that qualifies, every search at one address stops at the same counter, and verification evaluates that counter there.
- **One length per role.** Each role has the input length that spec section 3 gives it: 106 bytes for F, 86 for the digit hash, 126 for H, 510 for T at type 4 and 1,210 at type 1, 128 for D, and for I and the randomizer a fixed length plus the length of the message. The BLAKE2s-256 roles therefore have pairwise different lengths, and no two BLAKE2b calls of different roles hash the same input under the same key.

Mutation testing checks the invariants: three address bugs that no verifier detects (`fors_secret` without `first`, `wots_secret` without the chain, the derived-sibling address without the tree) pass the first four invariants and fail "one point per node", and all nine injected bugs are caught.

A2 and A3 need only the Rust crate. A4 needs the Lean trace, or a log-emitting mode of the Python implementation.
