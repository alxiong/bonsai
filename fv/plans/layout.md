# Project layout

Part of the [formal verification plan](../PLAN.md). Read with: [review-guide.md](review-guide.md) (CI), [roadblocks.md](roadblocks.md) (the register).

The layout separates what a reviewer must read from what the checker verifies. Three kinds of file need human inspection:

- the specification;
- the definitions that the theorems talk about (games, notions, the oracle declaration);
- the statements of the theorems.

All of them live in `Surface/`, which contains no proofs and is guarded by `fv/REVIEWED` ([CI](review-guide.md#ci)). Everything else is proof, and its correctness is the kernel's job.

```
fv/
  lakefile.toml              -- libraries BonsaiSpec and BonsaiProofs, executable vectors; requires VCVio
  lean-toolchain             -- the toolchain VCVio pins (leanprover/lean4:v4.36.0)
  lake-manifest.json         -- exact revisions of VCVio, Mathlib and their dependencies
  scripts/ci_checks.py       -- the source-text gates of review-guide.md (CI)
  REVIEWED                   -- hashes of the reviewed Surface/ files (review-guide.md)
  roadmap.edges              -- Figure 1 edges plus the departures in review-guide.md (advisory)
  Surface/                   -- the human-review surface: definitions and statements, no proofs
    Spec/                    -- executable Bonsai specification, generic in `Hashes m`
      Params.lean  Bytes.lean  Address.lean  Hash.lean  Digest.lean
      KeyGen.lean  Sign.lean  Verify.lean  Pruning.lean  Trace.lean
    Blake2.lean              -- RFC 7693 BLAKE2s and BLAKE2b, executable
    Games.lean               -- adversary type, query counting, the EU-CMA experiment
    Notions.lean             -- D4 to D14 as advantages; the rows of assumptions.md
    Oracle.lean              -- the ROM declaration (assumptions.md); the only file that introduces oracles
    SignerHyp.lean           -- assumptions.md
    Statements.lean          -- release statements and the other headline statements, as `def … : Prop`
  Roadmap/                   -- standard-model proofs, parametric; must not import Oracle or ROM/
    Counts.lean              -- Table 2 (review-guide.md)
    L1.lean L2.lean Chain.lean L3.lean L4.lean L5.lean Hops.lean
    T1.lean T2.lean T8.lean L6.lean L7.lean T6.lean   -- compositional finish
  Bonsai/                    -- Bonsai-specific standard-model proofs
    Enc.lean                 -- ENC1 to ENC4, OTS1, OTS2
    L1_wotsC.lean  L3P.lean  Prob.lean  Functional.lean  T6B.lean
  ROM/                       -- below the ROM line
    R.lean                   -- R1 to R5
    Coverage.lean            -- B3 and the adaptive argument of proof-coverage.md
    Direct.lean              -- direct finish: the custody and regular release theorems
    SharedBudget.lean        -- research target
    B1.lean … B5.lean  T7B.lean   -- compositional finish
    B6C.lean                 -- stretch goal (stretch-b6.md)
  Numerics/                  -- certified evaluation
    Num1.lean  Num2.lean  Num3.lean
  Pending.lean               -- the pending register (roadblocks.md); the only file with sorry
  Audit.lean                 -- release theorems, axiom audit, the advisory roadmap report
  Vectors.lean               -- executable: writes kat.json
  Refinement/                -- separate Lake package: requires BonsaiFV by path and the Aeneas library (Refinement/README.md)
    extract.sh               -- regenerates Extracted/ from src/ with Charon and Aeneas; --check for CI
    Extracted/               -- the generated Lean model of the verifier
      FunsExternal.lean      -- hand-written: the BLAKE2 boundary src/primitive.rs, defined by Surface/Blake2.lean
    Refinement/              -- byte conversions and the refinement proof verify_refines
```

Lake libraries:

- `BonsaiSpec`: `Surface/Spec`, `Surface/Blake2.lean` and `Vectors.lean`. It imports only Std and is executable. A reviewer compares it with `docs/spec.md`.
- `BonsaiProofs`: everything else. It imports Mathlib and VCVio.

The specification is written once, generic in the hash. As in [PR7], the hash functions are a structure `Hashes (m : Type → Type)`:

- With `m = Id` and `Surface/Blake2.lean`, the specification runs and produces vectors.
- With `m` the oracle computation of `Surface/Oracle.lean`, the same definitions are the security experiment.

**Statements first.** Each release theorem is a `def` in `Surface/Statements.lean`, and the proof file proves `theorem custody_release : Statements.CustodyBound := …`. A reviewer reads the claim without opening a proof, and the claim cannot drift when the proof changes.

**Axiom policy.**

- `BonsaiProofs` contains no `axiom`.
- The only `sorry` is in `Pending.lean`.
- `Refinement/` contains no `axiom`. Aeneas leaves the BLAKE2 boundary `src/primitive.rs` opaque, and `Refinement/Extracted/FunsExternal.lean` defines its functions by `Surface/Blake2.lean`. These definitions are the trusted statement that the Rust boundary computes them.
