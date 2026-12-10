# Open items

Part of the [formal verification plan](../PLAN.md). Read with: the file each item names.

- Write the attack of [generic-attack estimate (provisional)](proof-shared-budget.md#generic-attack-estimate-provisional) as an adversary of the game, with the fresh-message step and the count of neighbouring digit vectors with leading bit zero. The estimate gives $c \ge 1.93$ for every bound of the form $c \cdot q/2^{160}$, a security level of at most about 159.05 bits; it does not show that $c = 2$ is optimal.
- Bound the excess of the covered fraction over $2^{-160}$, $\mathbb{E}[(X - 2^{-160})^+]$, if the covered digests are to share the budget of the other events ([what stays additive](proof-shared-budget.md#what-stays-additive)). NUM2 bounds the mean only.
- Decide how the specification's "160-bit" claim reads, and record it in `docs/security.md`. The proven figures, for a single key in the classical ROM with $c_0 = 0$: $c = \tfrac{17}{8} + 2/2^{160}$, a security level of about 158.91 bits, for custody keys up to $2^{28}$ signatures (`custody_release_shared_prf`); $c = \tfrac{45}{16} + 2/2^{160}$, about 158.51 bits, for regular keys up to $2^{21}$ signatures (`regular_release_shared_prf`). The direct finish has $\tfrac{41}{8} + 2/2^{160}$, about 157.64 bits (`custody_release`), and $\tfrac{109}{16} + 2/2^{160}$, about 157.23 bits (`regular_release`). They are upper bounds on the advantage, not attacks.
- Decide whether spec section 5 states two rules explicitly that the Lean specification already follows: exhausting the one-time counter search of step 3 ends signing without a signature, as for the randomizer search of step 1; and the top-layer path of a regular signer ends with the seven derived siblings of spec section 4 item 3, as step 3 says for the lower layers ([deviations](deviations.md)).

Resolved:

- RB-T8: the collection notions take the tweak (role, address), and the specification is unchanged ([roadblocks.md](roadblocks.md#roadblocks)). The digit hash keeps address type 0.
- [BHK+19] Claim 23 (RB-L7): read from the copy of the paper at sphincs.org; L7 is proven (`Roadmap.L7.openPreAdvantage_le`). The paper is not in the papers folder.
- RB-B6: the two-block argument for the digit hash holds without a specification change. The first blocks of the experiment's G evaluations form a set of $2^{48} + 2^{40} + 2^{32}$ blocks that the public seed fixes, and the loss is the probability of a collision among their chaining values, below $2^{-160}$ for any number of queries ([the digit hash G](stretch-b6.md#the-digit-hash-g-rb-b6)).
- VCVio has a generic identical-until-bad lemma: `QueryImpl.AgreeUntilBad` with `prEvent_simulateQ_run_le_add_bad_left` and its companions, for stateful handlers in `StateT σ ProbComp` (`VCVio/OracleComp/SimSemantics/StateT/UntilBad.lean`), and total-variation and coupling forms in `VCVio/ProgramLogic/Relational/SimulateQ/`. It also has the hidden-seed, relabelling and deferred-sampling games that VCVio's SLH-DSA proof uses for unrevealed secrets. [VCVio map](lean-components.md#vcvio-map).
- [HK22] theorem numbers, checked against ePrint 2022/346:
  - WOTS-TW: Theorems 1 and 2;
  - SPHINCS+: Theorem 3;
  - FORS-secret term: equation 12;
  - DM-PRE from DM-DSPR and DM-SPR: Theorem 9;
  - quantum generic bounds: Table 1.
- The factor 3 of A-FORS-SK comes from [HK22] equation 12, which cites [BHK+19] Claim 23. [HK22] Theorem 9 is the keyed-hash analogue.
- Exhaustion semantics: the specification ends signing without a signature (spec section 5), the Lean `sign` returns `none`, and the Rust signer panics. [Refinement with Aeneas](rust-refinement.md#refinement-with-aeneas) states the refinement.
- Aeneas support for closures and iterators (Aeneas `nightly-2026.12.08-0a8562f`). Closures passed to `array::from_fn` or as `impl Fn` arguments, `let … else`, and `for` over integer ranges translate. `Iterator::fold`, `sum`, `zip` and `enumerate`, `RangeFrom`, `iter_mut`, `chunks_exact(_mut)` and `array::IntoIter` become axioms or fail to type-check, and so does a closure that captures `&mut` passed to `bool::then`. The extracted functions avoid them ([source constraints](../Refinement/README.md#source-constraints)). The signer's counter search and node computation translate without axioms: BLAKE2 goes through `src/primitive.rs`, the loops are indexed, and `wots::count_ones` has the steps of `u32::count_ones`, which the Aeneas library does not model.
- Lean toolchain: `Refinement/` is a separate Lake package on `fv/`'s toolchain, `leanprover/lean4:v4.36.0`, which is also the toolchain of the pinned Aeneas library. Aeneas and VCVio `258e173c` pin the same Mathlib revision and the same revisions of its dependencies, and `Refinement/` uses `fv/`'s package checkouts. It stays separate so that an Aeneas update does not move `fv/`'s pins and the `fv/` build does not depend on Aeneas ([Refinement/README.md](../Refinement/README.md#dependencies)).
