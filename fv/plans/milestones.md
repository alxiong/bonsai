# Milestones

Part of the [formal verification plan](../PLAN.md). Read with: [roadblocks.md](roadblocks.md).

Each item ends with its status in brackets: **done**, **proven** (the Lean statement holds with no `sorry`), **in progress** or **not started**. Proven items name their modules.

1. **Specification.** `Surface/Spec` and `Surface/Blake2.lean`, reproducing every case in `vectors/kat.json`. [**done**: `lake exe vectors --check` regenerates `vectors/kat.json` byte for byte in CI]
2. **Surface and pilot.** [**in progress**: `Surface/` is **done** except `Notions.lean` (**not started**); CI checks 1 to 4 and the advisory roadmap report are **done** (`#release` and `#roadmap_report` in `Audit.lean`); the pilot is **proven** up to R5 for the role H (`ROM.Collision`, `ROM.Presample`, `ROM.Instrumented`, `ROM.Pilot`)]
   - The rest of `Surface/` (games, notions, oracle declaration, signer hypotheses, statements) and the CI gates of the [review guide](review-guide.md#ci).
   - A pilot: one custody game hop, for example G3 → G3.1 (an H collision through L3), formalized with VCVio's oracle handlers and game-hop lemmas. The pilot decides how much of VCVio and its SLH-DSA development to reuse. The pilot is the class "an H query returning an honest node" of G3 → G3.1: the probability of an H collision at an honestly sampled point is at most $q/2^{160}$ in the instrumented experiment (`ROM.prEvent_honestUnique_and_hCollision_le`, `ROM.prEvent_hCollision_le`). Its connection to `Bonsai.extraction_keyGen` needs the statements listed under [organization in Lean](proof-direct.md#statements-still-to-prove).
3. **First milestone, in two parallel tracks.**
   - **V:** the Aeneas refinement `verify_refines`, after the parameter block is final, with Kani harnesses until then. [**proven**: `Refinement.verify_refines : Refinement.VerifyRefines` (`Refinement/Refinement/Verify.lean`), with the axioms `propext`, `Classical.choice` and `Quot.sound`, checked by `Refinement/Refinement/Audit.lean`; the CI job `refinement` runs `extract.sh --check` and builds the package ([CI](review-guide.md#ci))]
   - **S:** the custody security theorem by the direct finish. In order:
     - the deterministic layer: ENC1 to ENC3, OTS1, OTS2, L1, L2, CHAIN, L3 to L5, `Roadmap.Counts`, [functional theorems](lemmas.md#functional-theorems), NUM1; [**proven**: ENC1 to ENC3 (`Bonsai.Enc`; ENC3 without the cached seed-block state), OTS1 and OTS2 (`Bonsai.Ots`), L1 with its WOTS+C instance (`Roadmap.L1`, `Bonsai.L1_wotsC`), L2, CHAIN, L3, L4, L5 (`Roadmap.*`), L3P (`Bonsai.L3P`), `Roadmap.Counts`, the functional theorems (`Bonsai.Functional`, `Bonsai.Sizes`), NUM1 (`Numerics.Num1`); the extraction theorem `Bonsai.extraction`, the deterministic part of RB-CLASS, for both modes]
     - R1, R2 and R5; [R1 **proven** with ENC2 (`Bonsai.Enc`); R5 **proven** for the roles F, H and T in both modes (`Bonsai.Classify`, `ROM.honestUnique_instrumented`); R2 **not started**]
     - the coverage argument: B3 with PROB5, and NUM2; [**proven**: NUM2 (`Numerics.Num2`); B3 and PROB5 **not started**]
     - PROB2; [**not started**]
     - the per-event bounds of [direct finish](proof-direct.md#direct-finish); [**in progress**: the collision classes of F, H and T are **proven** for custody keys, with one bound $q/2^{160}$ for the three roles together (`ROM.prEvent_collisionWin_le`); the assembly `ROM.direct_bound` is **proven** relative to the pending register `ROM.Pending`; the digit-hash collision and the exhausted search are **in progress**; the hidden-preimage events (RB-R2), FORS coverage (RB-B3), the collision classes of regular keys and the preimage of a derived sibling are **not proven**]
     - NUM3, giving the release theorem with its explicit $c$. [**not started**]
4. **Signer invariants.** RB-SIGN steps 1 and 2: the smallest-counter search and the signed node in Rust, with the exhaustion semantics of [refinement with Aeneas](rust-refinement.md#refinement-with-aeneas). Step 1 is part of milestone 3. [step 1 **proven** (`Bonsai.Ots`); step 2 **not started**; the address checks A1 to A3 of [address uniqueness](address-uniqueness.md) are **done**, A4 **not started**]
5. **Regular mode.** L3P, PROB1, PROB3 and the regular numerics, giving the regular release theorem. [**in progress**: L3P, regular-mode extraction and the regular value of NUM2 are **proven**]
6. **Research target.** The shared-budget accounting (R3, R4) toward $c \le 2$. [**not started**]
7. **Compositional finish (optional).** T1, T2, T8, L6, L7 (RB-T2, RB-L7, RB-T8), B1, B2, B4, B5, T6-B and the compositional NUM3. [**not started**]
8. **Full signer refinement.** RB-SIGN step 3. [**not started**]
9. **Stretch.** B6-C ([the B6 stretch goal](stretch-b6.md)), after milestones 3 and 5. [**not started**]
