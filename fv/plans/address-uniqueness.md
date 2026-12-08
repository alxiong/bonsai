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

| ID | Check | What it establishes | Tool |
| --- | --- | --- | --- |
| A1 | Injectivity of each address helper on the fields it encodes:<ul><li>`Position::address` on (layer, tree, kind, words);</li><li>`tree_node` on (layer, tree, height, index), since it ignores the leaf;</li><li>`fors_node` on (layer, tree, leaf, height, index);</li><li>`Position::new` on (layer, index), as a round trip.</li></ul> | ENC1 for the Rust encoder, for all inputs | Kani: two symbolic inputs that agree outside the encoded fields; equal outputs imply equal encoded fields. The functions are straight-line, so the proof is exhaustive. |
| A2 | An address log. Behind a test-only feature, every call to F, H, T, the digit hash and keyed BLAKE2b records (oracle, address, payload). A test runs key generation and many signatures and checks four invariants. | R5, OTS1, OTS2 and ENC2 on every call of the run, including secret derivation and derived siblings | Rust test; regular mode by default, custody as an ignored long test |
| A3 | Position coverage. A test-only entry point signs at a chosen position, and A2 runs at the edge cases: J = 0, J = 2^32 − 1, bit 31 set (custody), each pruning boundary, the first and last leaf of every layer and FORS tree. | A2 at the indices where shift and mask bugs appear | proptest over positions and messages |
| A4 | Differential address log. The log of A2 is compared, call by call, with the log that `Surface/Spec/Trace.lean` produces for the same key and message, and before that with the Python implementation. | the Rust signer's calls equal the specification's on every sampled run, so ENC4 transfers to them | proptest, or cargo-fuzz over (seed, message) |

The four invariants of A2:

- **One payload per point.** For F, H and T, a repeated (oracle, address) always carries the same payload. Recomputing a node is allowed; reusing an address for a different input is not.
- **One signed node per one-time key.** For the digit hash, each address carries one signed node across all signatures. Only the counter varies.
- **One counter per one-time key.** Each address releases one counter across all signatures.
- **One length per role.** Each role has its own input length, and the lengths of different roles differ: 106 bytes for F, 86 for the digit hash, 126 for H.

A2 and A3 need only the Rust crate. A4 needs the Lean trace, or a log-emitting mode of the Python implementation.
