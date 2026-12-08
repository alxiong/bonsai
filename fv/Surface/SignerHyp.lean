import Surface.Spec.Params

/-!
# Signer hypotheses

The smallest-counter rule, the signing budget and one public seed per key.

Plan: `fv/plans/assumptions.md` (hypotheses on signers).

These are the conditions, other than the random-oracle model, under which the security statements
of `Surface/Statements.lean` speak about a deployed key. One of them is a premise of the
statements, and two are properties that the experiment `Games.experiment` has by construction:

- **Signing budget** (spec section 5). The key signs at most `2^21` messages in regular mode and
  `2^28` in custody mode. This is the premise `SignerHyp`: the number of signing queries in the
  experiment is within the budget of the mode. A deployment must enforce the budget.
- **Smallest qualifying counter.** In the experiment the signing oracle is the specification's
  `sign`, which takes the smallest accepted counter for the randomizer and for each one-time key
  (`Spec.smallestCounter`). So this is not a field of `SignerHyp`. A deployed signer has the
  property when it computes `Spec.sign`: this is the signer refinement of
  `fv/plans/rust-refinement.md`.
- **One public seed per key.** The experiment has one key and samples its public seed `S`
  uniformly, independently of `K`. So this is not a field of `SignerHyp` either. The statements
  say nothing about several keys that share a seed, and a deployment must give each key a fresh
  uniform `S`.
-/

namespace Surface

open Spec

/-- The signing budget of a key mode (spec section 5). -/
def signingBudget : Mode → Nat
  | .regular => 2 ^ 21
  | .custody => 2 ^ 28

/-- The hypothesis on the signer of a key of mode `mode` that answers at most `qs` signing
queries. -/
structure SignerHyp (mode : Mode) (qs : Nat) : Prop where
  /-- The number of signing queries is within the budget of the mode. -/
  budget : qs ≤ signingBudget mode

end Surface
