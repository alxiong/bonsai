# Milestones

Part of the [formal verification plan](../PLAN.md). Read with: [roadblocks.md](roadblocks.md).

1. **Specification.** `Surface/Spec` and `Surface/Blake2.lean`, reproducing every case in `vectors/kat.json`.
2. **Surface and pilot.**
   - The rest of `Surface/` (games, notions, oracle declaration, signer hypotheses, statements) and the CI gates of the [review guide](review-guide.md#ci).
   - A pilot: one custody game hop, for example G3 → G3.1 (an H collision through L3), formalized with VCVio's oracle handlers and game-hop lemmas. The pilot decides how much of VCVio and its SLH-DSA development to reuse.
3. **First milestone, in two parallel tracks.**
   - **V:** the Aeneas refinement `verify_refines`, after the parameter block is final, with Kani harnesses until then.
   - **S:** the custody security theorem by the direct finish. In order:
     - the deterministic layer: ENC1 to ENC3, OTS1, OTS2, L1, L2, CHAIN, L3 to L5, `Roadmap.Counts`, [functional theorems](lemmas.md#functional-theorems), NUM1;
     - R1, R2 and R5;
     - the coverage argument: B3 with PROB5, and NUM2;
     - PROB2;
     - the per-event bounds of [direct finish](proof-direct.md#direct-finish);
     - NUM3, giving the release theorem with its explicit $c$.
4. **Signer invariants.** RB-SIGN steps 1 and 2: the smallest-counter search and the signed node in Rust, with the exhaustion semantics of [refinement with Aeneas](rust-refinement.md#refinement-with-aeneas). Step 1 is part of milestone 3.
5. **Regular mode.** L3P, PROB1, PROB3 and the regular numerics, giving the regular release theorem.
6. **Research target.** The shared-budget accounting (R3, R4) toward $c \le 2$.
7. **Compositional finish (optional).** T1, T2, T8, L6, L7 (RB-T2, RB-L7, RB-T8), B1, B2, B4, B5, T6-B and the compositional NUM3.
8. **Full signer refinement.** RB-SIGN step 3.
9. **Stretch.** B6-C ([the B6 stretch goal](stretch-b6.md)), after milestones 3 and 5.
