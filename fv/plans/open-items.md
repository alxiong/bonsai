# Open items

Part of the [formal verification plan](../PLAN.md). Read with: the file each item names.

- Work out the attack of [generic-attack estimate (provisional)](proof-shared-budget.md#generic-attack-estimate-provisional) end to end, including the fresh-message step and the count of neighbouring digit vectors with leading bit zero, before stating that $c = 2$ is optimal.
- Decide how the specification's "160-bit" claim reads once milestone S fixes $c$, and record it in `docs/security.md`.
- Obtain [BHK+19] for Claim 23 (RB-L7), if the compositional finish is pursued.
- Decide RB-T8, if the compositional finish is pursued: restate the collection notions, or give the digit hash its own address type.
- RB-B6: write down the two-block argument for the digit hash before B6-C starts. If it needs a specification change, it is cheaper to make before the parameter block is frozen.
- Aeneas support for closures and iterators, in the verifier and in the signer's counter search: check the current release before refactoring.
- Choose the Lean toolchain together with the Aeneas and VCVio versions, or keep `Refinement/` as a separate package.

Resolved:

- VCVio has a generic identical-until-bad lemma: `QueryImpl.AgreeUntilBad` with `prEvent_simulateQ_run_le_add_bad_left` and its companions, for stateful handlers in `StateT σ ProbComp` (`VCVio/OracleComp/SimSemantics/StateT/UntilBad.lean`), and total-variation and coupling forms in `VCVio/ProgramLogic/Relational/SimulateQ/`. It also has the hidden-seed, relabelling and deferred-sampling games that VCVio's SLH-DSA proof uses for unrevealed secrets. [VCVio map](lean-components.md#vcvio-map).
- [HK22] theorem numbers, checked against ePrint 2022/346:
  - WOTS-TW: Theorems 1 and 2;
  - SPHINCS+: Theorem 3;
  - FORS-secret term: equation 12;
  - DM-PRE from DM-DSPR and DM-SPR: Theorem 9;
  - quantum generic bounds: Table 1.
- The factor 3 of A-FORS-SK comes from [HK22] equation 12, which cites [BHK+19] Claim 23. [HK22] Theorem 9 is the keyed-hash analogue.
- Exhaustion semantics: the specification ends signing without a signature (spec section 5), the Lean `sign` returns `none`, and the Rust signer panics. [Refinement with Aeneas](rust-refinement.md#refinement-with-aeneas) states the refinement.
