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

The Lean specification implements the [Bonsai design](../docs/spec.md). The Lean development follows the mathematical roadmap [`sphincs-roadmap.typ`](sphincs-roadmap.typ), which lays out the reductions of the SPHINCS+ security proof and the places where Bonsai departs from them. The docstrings cite its items (D1, T6, T7, B6, ...).

## Layout

| Path | Contents |
| --- | --- |
| [`BonsaiSpec/Scheme/`](BonsaiSpec/Scheme) | The hash-generic specification: parameters, addresses, WOTS+C, FORS, the hypertree, key generation, signing, verification and the signature codec |
| [`BonsaiSpec/Concrete/`](BonsaiSpec/Concrete) | RFC 7693 BLAKE2s and BLAKE2b, and the scheme run with them |
| [`BonsaiSpec/Security/`](BonsaiSpec/Security) | The random-oracle declaration, the EU-CMA experiment, the hash-function notions, the compression model, the assumptions and the security statements |
| [`BonsaiProof/`](BonsaiProof) | The proofs, one folder per layer: `Generic/` and `Numerics/` (no scheme), `Scheme/` (lemmas about the specification), `StandardModel/` (T6), `ROM/` (T8, T9) and `Compression/` (T10) |
| [`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean) | The release theorems, each at its full type with a one-line proof |
| [`Audit.lean`](Audit.lean) | The release gate `#release` and the axioms of the main results |
| [`Vectors.lean`](Vectors.lean) | Writes `vectors/kat.json` from the specification, or checks the file against it |
| [`scripts/ci_checks.py`](scripts/ci_checks.py), [`REVIEWED`](REVIEWED) | The source checks, and the hashes of the reviewed files |

Each file opens with a docstring that lists its statements. The labels in the docstrings, such as L2, T6 or D14, name items of the roadmap.

## What to review

A reader who wants to trust the development reads three things. If they are right and the build passes, the Lean kernel has checked everything else.

1. **The specification and the statements**, every file of `BonsaiSpec/`. `Scheme/` and `Concrete/` must be the scheme of [`docs/spec.md`](../docs/spec.md). In `Security/`, `Statements.lean` gives the form of every claim, `Games.lean` and `Oracle.lean` the EU-CMA experiment and the random oracles, `Compression.lean` the ideal compression model, and `Assumptions.lean` collects what the statements assume.
2. **[`BonsaiProof/Theorems.lean`](BonsaiProof/Theorems.lean)**: each release theorem at its full type. Its proof only names the theorem of `BonsaiProof/` that carries it.
3. **[`Audit.lean`](Audit.lean)**: `#release thm` accepts `thm` only if its type is a release statement applied to closed arguments, it has no hypotheses of its own, and it uses no axiom other than `propext`, `Classical.choice` and `Quot.sound`. One `#release` line per release theorem, then `#print axioms` for the main results that are not release theorems.

`REVIEWED` holds the hashes of the files of items 1 and 2 at their last review, and CI fails when one of them changes without a new sign-off.

## Release theorems

The security theorems are single-key EU-CMA bounds of the form `Adv ≤ c · q / 2^160 + η`, where `q` counts the adversary's hash queries (compressions in the compression model), the verification of its output included. The signing budget is `2^28` signatures for a custody key and `2^21` for a regular key. In the random-oracle model `η ≤ 2^-160` for `q ≤ 2^160`; in the compression model `η = 0`.

| Theorem | Model | `c` | `160 − log₂ c` |
| --- | --- | --- | --- |
| `completeness` | every hash family | | |
| `custody_release` | ROM, direct finish (T8) | `33/8 + 2^-160` | 157.96 |
| `regular_release` | ROM, direct finish (T8) | `11/2 + 2^-160` | 157.54 |
| `custody_release_shared` | ROM, shared budget (T9) | `17/8 + 2^-160` | 158.91 |
| `regular_release_shared` | ROM, shared budget (T9) | `9/4 + 2^-160` | 158.83 |
| `custody_releaseC` | ideal compression (T10) | `5/2` | 158.68 |
| `regular_releaseC` | ideal compression (T10) | `41/16` | 158.64 |

The table lists the reviewed statements. The stronger [`Compression.custodyBoundJoint`](BonsaiProof/Compression/Release.lean) proves `c = 17/8` (158.91 bits) with `η = 0` under the same custody budget. It bounds hidden WOTS and FORS guesses together. The reviewed `custody_releaseC` follows by weakening.

`Theorems.lean` also states the standard-model theorem T6 for both key modes (`t6_custody`, `t6_regular`). It bounds the advantage by advantages against hash-function notions, for any hash family. It is not a release theorem, since it gives no security level by itself.

## Checks

In `fv/`:

- `lake build --wfail` builds both libraries and the executable `vectors`, and checks every `#release` line.
- `lake exe vectors --check ../vectors/kat.json` recomputes [`vectors/kat.json`](../vectors/kat.json) from the specification with BLAKE2 and compares it byte for byte. The Rust tests write the same file from the Rust signer, so the two agree on its 36 cases: the keys, the intermediate values, ten honest signatures, and the verdict of `verify` on all 36, most of them altered signatures, messages or contexts. This is evidence for these fixtures only, not a proof that the Rust code is the specification.
- `python3 -I scripts/ci_checks.py` checks the hashes in `REVIEWED` and rejects `sorry`, `axiom` declarations, `native_decide` and `bv_decide`. It also checks the *ROM line*: `Generic/`, `Numerics/`, `Scheme/` and `StandardModel/` never import the random-oracle declaration, so T6 holds for any hash function. The three files of `StandardModel/` that state T6 about the oracle experiment are listed as the only exception.

The workflow [`fv.yml`](../.github/workflows/fv.yml) runs all three.
