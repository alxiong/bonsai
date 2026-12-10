# Formal Verification of Bonsai

## Background

Apple's [verification of `corecrypto`](https://security.apple.com/blog/formal-verification-corecrypto/) checks the portable C code against NIST FIPS 203 and 204. It also checks that the ARM64 replacements match the C subroutines.

H = human-written artifacts, G = generated artifacts, T = trusted components.

Isabelle proof scripts are H. The [Isabelle kernel](https://isabelle.in.tum.de/overview.html) (T) checks the logical inferences.

### Portable C correctness

Apple writes the Cryptol model by hand from the portable C code.

```text
[NIST FIPS 203/204 (H)] -- (manual) --> [Isabelle FIPS spec (H)]                        [Cryptol implementation model (H)]      [Portable C (H)]
                                          ^           ^                                         |                  ^                   |
                                          |           |                              cryptol-to-isabelle (T)       |               Clang (T)
                                          |           |                                         v                  |                   v
                                          |           |                             [Cryptol in Isabelle (G)]      |             [LLVM IR (G)]
                                          v           |                                         ^                  |                   ^
                       [ML-KEM security proof* (H)]   +----- Isabelle refinement proof (H) -----+                  +----- SAW (T) -----+
```

Paired upward arrows point to the two artifacts that a proof or check relates.

Isabelle proves that the translated Cryptol model refines the Isabelle FIPS spec. SAW checks the C code in LLVM IR against the Cryptol model. Together these checks establish functional correctness for the inputs that Apple's proofs cover, under Apple's stated assumptions.

The asterisk marks a possible extension to Apple's workflow. A human-written Isabelle proof could use the FIPS 203 model to prove IND-CCA security under stated cryptographic assumptions.

### Portable C and ARM64 equivalence

```text
   [Portable C subroutine (H)]                     [ARM64 replacement (H)]
                |                                             |
         AutoCorres2 (T)                          Isabelle ARM64 model (T)
                v                                             v
       [C in Isabelle (G)]                         [ARM64 in Isabelle (G)]
                ^                                             ^
                +------ Isabelle equivalence proof (H) -------+
```

Isabelle uses `refine_arm64` to help prove that each ARM64 replacement is equivalent to its C subroutine. Apple combines that result with the C correctness proof.

## Bonsai's FV Pipeline

A = AI-assisted Lean source. The Lean kernel (T) checks the proofs.

```text
                                                                              +-------------------------------------------------------------+
                                                                              |                                                             |
[Bonsai design] -- auto-fv --> [Hash-generic Lean spec (A)]        [BLAKE2b/s in Lean (A)]               [Rust implementation (H)]          |
                                     |           |                            |                               ^              |              |
                                     |           +--------------+-------------+                               |         Charon (T)          |
                                     |                     Instantiate                                        |              v              |
                                     |                          v                                             |   [MIR-derived LLBC (G)]    |
                                     |               [Bonsai Lean impl (A)]                                   |              |              |
                                     |                  ^              |                                      |         Aeneas (T)          |
                                     |                  |        Vectors.lean                                 |              v              |
                                     |                  |              v                                      |  [Rust model in Lean (G)]   |
                                     |                  |       [kat.json (G)] --- Rust differential tests ---+              ^              |
                                     |                  |                                                                    |              |
                                     |                  +-------------------- Lean refinement proofs (A) --------------------+              |
                                     v                                                                                                      |
+-------------------------------------------------------+                                                                                   |
|               EU-CMA proofs (A)                       |                                                                                   |
| Standard-model bound in terms of primitive advantages |                                                                                   |
+-----------------------------+-------------------------+                                                                                   |
                              |                                                                                                             |
             +----------------+----------------------+                                                                                      |
             |                                       |                                                                                      |
             v                                       v                                                                                      |
    [ROM security bits]              [Compression-model security bits]   <------------ block construction + ideal compressions -------------+
```

The Lean spec follows the [Bonsai design](../docs/spec.md). It takes the hash family as a parameter and uses Bonsai's fixed scheme dimensions. The [executable reference](Surface/Spec/Concrete.lean) supplies `Hashes.blake2`.

Lean and Rust each reproduce the [test vectors](../vectors/kat.json) and check the expected verifier results. The 27 differential test cases include key generation and signing in both modes. They check exact signature bytes and the 7,812-byte signature size. Rejection cases include wrong lengths, altered signature fields, and mismatched keys or messages. The tests check agreement only for these fixtures.

Charon reads rustc's MIR and writes `bonsai.llbc`. The [extraction script](Refinement/extract.sh) passes that file to Aeneas to model `verify`, `key_gen`, and `sign_honest` in Lean.
The [refinement proofs](plans/rust-refinement.md#refinement-with-aeneas) establish these guarantees for the extracted Rust functions.

- `verify` returns exactly the Lean reference's accept or reject result for every public key, message, and signature byte string, including malformed inputs. The extracted verifier returns normally without panic, overflow, or divergence.
- `key_gen` returns a key that satisfies the signer's invariants. For each 40-byte secret, public seed, and key mode, its abstract secret key and its exact public key bytes match the Lean reference. The model also returns the secret input and three scratch slots zeroed.
- `sign_honest` writes exactly the 7,812 bytes of the Lean reference's encoded signature for every built key and message for which the reference returns a signature. If the reference returns `none` because the randomizer search or a one-time counter search is exhausted, the Rust model returns an assertion failure. `signer_refines` combines key generation and signing in one theorem, from the input secret to the signature bytes.

The [public Rust wrappers](../src/sign.rs) connect these theorems to the API. `SigningKey::build` calls `key_gen`. `SigningKey::sign` supplies an output buffer to `sign_honest` and returns that buffer. The connection relies on reading those wrapper calls in the Rust source.

Charon skips the bodies of the functions in `src/primitive.rs`. The [Lean boundary definitions](Refinement/Extracted/FunsExternal.lean) supply the expected BLAKE2 results and model `wipe` as writing zeros. The refinement guarantees for Rust assume that the actual boundary functions produce those results.

The [standard-model theorem](ROM/T6B.lean) works for any fixed hash family. It bounds EU-CMA advantage by the advantages of explicit attacks on the underlying primitives, including SM-TCR and SM-UD, plus the probability of counter exhaustion.

The hash-level random-oracle model gives each of the spec's four hash primitives an independent random oracle. A separate [ROM proof](plans/goals.md#security-level) bounds the EU-CMA forgery probability in that model. Under the stated signing limits, the bounds give about 158.91 bits for custody mode and 158.51 bits for regular mode.

The [compression model](Surface/Compression.lean) reuses block packing and the initial state from `Surface/Blake2.lean`. Its block loop takes a compression function as a parameter. A [Lean theorem](ROM/B6CBlake2.lean) proves that this construction matches the executable BLAKE2 when given the real compression function. The security experiment supplies ideal compression functions. The bound keeps the leading coefficient from the hash-level ROM, adds a loss term, and measures the cost in compression queries.
