# Goals and scope

Part of the [formal verification plan](../PLAN.md). Read with: nothing else; this is the background for every other file.

## Security level

**Cost model.** An adversary's cost is $q$, the number of queries it makes to the BLAKE2 oracles, counted with repetitions; counting distinct queries instead would need a memoization argument that is not formalized ([game semantics](assumptions.md#hypotheses-on-signers-and-game-semantics)). This count includes the hashes needed to verify its forgery. Signing queries are counted separately as $q_s$, and $q_s$ must not exceed the budget $B$ of the key mode (spec section 5):

- $B = 2^{21}$ for regular keys;
- $B = 2^{28}$ for custody keys.

**The convention on $q$.** That $q$ includes the hash queries of the verification is the standard assumption of proofs in the random-oracle model, made without loss of generality: the adversary has itself made the hash queries that check its forgery. In Lean, `Adversary.QueryBound` bounds the hash queries of `Adversary.forgeAndVerify`, the adversary's program followed by `verify` on its output (`Surface/Games.lean`). The convention is the reason why the release bounds have $c_0 = 0$.

- **An adversary that does not verify.** If its program makes at most $q'$ hash queries, its cost is at most $q' + V$, and the bounds apply with $q = q' + V$. Here $V = 656$ is the largest number of hash queries of one verification: 2 for the two digest stages, 199 for FORS (a leaf and ten parents in each of the eighteen trees, and one call of T), and 149, 149 and 157 for the three layers (the digit hash, $53 \cdot 7 - 232 = 139$ chain steps, one call of T, and 8, 8 and 16 parents). $V$ is a count of the hash calls of `Surface/Spec/Verify.lean`. It is not a theorem of the development, and no statement depends on it.
- **The convention of T7.** The generic bounds of `fv/sphincs-roadmap.typ` have the form $(q + 1)/2^n$: there $q$ counts the adversary's queries only, and the 1 is the final output point of one reduction. That is the meaning of $c_0 = 1$ in the constants of the compositional finish (`Numerics.Num3C`). In the proofs of the release theorems every hash query of the verification can hit a target, so the verification is counted in full, inside $q$.
- **The compression model.** There the cost counts compressions, and the verification is counted in the cost as well. Its number of compressions has no constant bound: the first digest stage hashes the $80 + |M|$ bytes of the label, the randomizer, the public key and the message with BLAKE2b, one compression for each 128 bytes. An adversary that does not verify would add a number that depends on the message it outputs, so no constant $c_0$ accounts for it (`Surface/Compression.lean`).

**Definition.** A key mode has *security level $\lambda$* if, for every adversary with $q$ queries and $q_s \le B$ signing queries,

```math
\mathrm{Adv}^{\text{eu-cma}} \le c \cdot \frac{q + c_0}{2^{160}} + \eta, \qquad \lambda = 160 - \log_2 c,
```

where:

- 160 is the security parameter `Surface.Statements.securityBits`, defined as $8 \cdot$ `nodeBytes`, the bits of a node. `Statements.Bound`, `Statements.LowerOrder` and `Compression.BoundC` are written with `2 ^ securityBits`; the constants of the release theorems are numerals;
- $c$ and $c_0$ are explicit finite constants (`ℝ≥0` in `Surface.Statements.SecurityLevel`). The statement has content only while $c \cdot (q + c_0) < 2^{160}$, so a reader of a release theorem checks the values of $c$ and $c_0$;
- $\eta \le 2^{-160}$ for all $q \le 2^{160}$. It collects the lower-order terms: collisions of the 512-bit stage I, and exhausted counter searches. The key-guess terms $q/2^{320}$ (the 320-bit key K, and the second term of each guess of SK.seed and SK.prf) are linear in $q$ and equal $2^{-160}$ at $q = 2^{160}$, so they are counted in $c$, each adding $2^{-160}$ to it, and $\eta$ keeps only the terms of the stage I ($q \cdot q_s/2^{512}$ and $(q + q_s)^2/2^{513}$ for custody keys, $3(q + 2^{32} q_s)^2/2^{513}$ for regular keys) and the exhaustion terms; NUM3 fixes the constants.

The specification calls Bonsai 160-bit secure, and `docs/security.md` sets the target as 160-bit classical preimage resistance. Milestone S and its regular-mode extension make this precise, with the $c$ that the proof reaches and $c_0 = 0$: $c = \tfrac{41}{8} + 2/2^{160}$ for custody keys (`custody_release`), so $\lambda \approx 157.64$, and $c = \tfrac{109}{16} + 2/2^{160}$ for regular keys (`regular_release`), so $\lambda \approx 157.23$. The shared-budget finish lowers the constants to $c = \tfrac{17}{8} + 2/2^{160}$ for custody keys (`custody_release_shared_prf`), so $\lambda \approx 158.91$, and $c = \tfrac{45}{16} + 2/2^{160}$ for regular keys (`regular_release_shared_prf`), so $\lambda \approx 158.51$. The same constants hold in the compression model of B6-C, where the hash primitives are composed from two ideal compression functions and the cost counts compressions (`custody_releaseC`, `regular_releaseC`), with $\binom{N_S + 1}{2} 2^{-256} + (q_b^2 + 2 q_b)/2^{512}$ added to $\eta$ for $N_S = 2^{48} + 2^{40} + 2^{32}$ and $q_b = q + 2^{96} q_s + 2^{64}$, which keeps $\eta \le 2^{-160}$ for $q \le 2^{160}$ ([B6 as a theorem](stretch-b6.md)).

## Research target

A sharper accounting may reach $c \le 2$, so $\lambda \ge 159$ (G160). It charges each oracle query once across all events, instead of charging every event against the full budget ([accounting](proof-shared-budget.md#accounting)).

It is proven for the events that are bounded in the run of the direct finish itself and for the query keyed by SK.prf: the collisions of F, H and T, the digit-hash collision, the preimage of a derived sibling, the guessed or accepted randomizers and the query keyed by SK.prf share one budget, with $c = \tfrac{17}{8} + 2/2^{160}$, about 2.125, for custody keys (`custody_release_shared_prf`) and $c = \tfrac{45}{16} + 2/2^{160}$, about 2.8125, for regular keys (`regular_release_shared_prf`) ([what is proven](proof-shared-budget.md#what-is-proven)). The hidden inputs and the covered digests are added ([what stays additive](proof-shared-budget.md#what-stays-additive)): for custody keys the constant is 1 for the shared budget, 1 for the hidden inputs and $\tfrac18$ for the covered digests, and for regular keys it is $\tfrac{25}{16}$, 1 and $\tfrac14$. With the query keyed by SK.prf on a budget of its own the constants are $\tfrac{25}{8} + 2/2^{160}$ and $\tfrac{59}{16} + 2/2^{160}$ (`custody_release_shared`, `regular_release_shared`).

The rest is a research target, not a milestone. It depends on adaptive arguments that no source states for this construction. A generic-attack estimate gives $c \ge 1.93$ for every bound of this form, a security level of at most about 159.05 bits, and $c = 2$ is the floor of a bound on the union of the events ([generic-attack estimate (provisional)](proof-shared-budget.md#generic-attack-estimate-provisional)); the estimate is provisional.

The goal is classical. With $n = 160$, generic quantum search reaches about $2^{80}$ (`docs/security.md`), and quantum bounds are out of the current scope; the compositional finish is the route to them.

## One game sequence, three finishes

Every finish uses the game sequence of T6 (the hop table of the notes, with Bonsai's hops added) and the extraction lemmas of Figure 1. They differ in how the bad event of each hop is bounded:

| Finish | How each event is bounded | Expected $c$ | Status |
| --- | --- | --- | --- |
| Direct | In the ROM, each event against the full budget, then summed. | The sum of per-event constants, computed by NUM3 and proven: about 5.125 (custody) and 6.8125 (regular). | milestones S and 5, proven |
| Shared budget | In the ROM, the target hits, the randomizers and the query keyed by SK.prf together, each query charged once; the hidden inputs and the covered digests added. | 2 as the target. Proven: $\tfrac{17}{8} + 2/2^{160}$, about 2.125 (custody), and $\tfrac{45}{16} + 2/2^{160}$, about 2.8125 (regular). | the target hits, the randomizers and the query keyed by SK.prf on one budget: proven (`custody_release_shared_prf`, `regular_release_shared_prf`); $c \le 2$: research target |
| Compositional | Through the standard-model theorem T6-B and the generic bounds B1 to B6, as Figure 1 draws it. | T6-B has no constant: it is an inequality between advantages. With the classical constants of the generic bounds, $\tfrac{153}{8} + 2^{-160}$, about $2^{4.26}$ (custody), and $\tfrac{81}{4} + 2^{-160}$, about $2^{4.34}$ (regular), with $c_0 = 1$ (`Numerics.Num3C`) | T6-B is proven (`t6b_custody`, `t6b_regular` in `Audit.lean`; [compositional finish](proof-compositional.md#what-is-proven)); T7-B, the generic bounds, is deferred, since classically it would give about 155.7 bits where the shared-budget finish proves 158.9 |

The direct finish comes first because it avoids the hardest standard-model steps: the UD hybrid of T1 and T2, the DSPR argument of L6, and the FORS-secret bound L7, whose source is not in the papers folder. In the ROM, an unrevealed honest value is a fresh random value, and the events these steps handle become preimage events at a known point.

The compositional finish produces the theorem in the literature's shape. That shape is the one that would carry over to quantum statements.

## Scope

In scope:

- Single-key EU-CMA security in the classical ROM, with every assumption an explicit hypothesis.
- Functional correctness of key generation, signing and verification in both key modes.
- Refinement of the Rust verifier (`src/verify.rs` and the code it calls).
- The signer invariants the security proof uses: the smallest qualifying counter, one signed node per one-time key, and distinct addresses.
- An algorithm-level leakage statement for the signer.

Out of scope:

- A FIPS 205 formalization. Bonsai changes the address encoding, the hash instantiation, the one-time signature, the message digest and the key derivation, so a FIPS 205 module would share little code with Bonsai.
- QROM proofs, for now. Quantum bounds enter only as hypotheses that cite the literature. A QROM statement is future work and is to be proven through the compositional finish: T6-B with quantum generic bounds for the notions.
- Multi-key security.
- Physical side channels (power, electromagnetic emission, fault injection).
- The Ledger firmware, including `rounds.S`. It is checked by vectors and emulator runs only.
