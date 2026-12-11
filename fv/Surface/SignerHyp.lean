import Surface.Spec.Params

/-!
# Signer hypotheses

The smallest-counter rule, the signing budget and one public seed per key.

Plan: `fv/plans/assumptions.md` (hypotheses on signers).

A security theorem about a signature scheme speaks about a deployed key only if the deployed
signer behaves as the signer of the theorem. Bonsai puts three requirements on signers that no
verifier can check: a signer that breaks one still produces signatures that verify.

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

**Why each matters.**

- Every signature reveals FORS secrets at one position, and a forger needs a fresh digest whose
  eighteen leaves are already revealed. The chance of that grows quickly with the number of
  signatures, and the bound of the release statements holds only up to the budget: spec
  section 5 gives a forger's chance per guess, averaged over keys, of about 2^-162.8 for a
  regular key at 2^21 signatures and 2^-163.5 for a custody key at 2^28. Nothing in a signature
  shows how many signatures its key has made, and the reference signer keeps no count, so the
  budget is a premise of the theorem and a duty of whoever operates the key.
- A one-time key that releases two digit sets can be forged in about 2^62 hash trials (median)
  (spec section 5, `Surface/Spec/Counter.lean`). The verifier accepts any qualifying counter, so
  only the signer's computation keeps the rule. The Rust signer is proven to compute `Spec.sign`
  with BLAKE2 (`fv/Refinement/`), counter search included.
- The address in a hash input names a place within a key but not the key, so keys that share a
  public seed share every hash function and pool their second-preimage targets (spec section 4).
  The statements are single-key statements; they make no claim about keys with a shared seed.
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
