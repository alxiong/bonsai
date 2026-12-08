# Stretch goal: B6 as a theorem

Part of the [formal verification plan](../PLAN.md). Read with: [assumptions.md](assumptions.md) (the oracle declaration), [roadblocks.md](roadblocks.md) (RB-B6).

The idealized B6 treats each BLAKE2 call as one random function, whatever the number of compressions it takes. For a 160-bit claim, that idealization needs justification. An iterated hash with a $c$-bit chaining state behaves like a random oracle only up to about $2^{c/2}$ queries, and $2^{128}$ for BLAKE2s-256 is below $2^{160}$. The specification's hash rule (spec section 3) is the design's answer to this:

- BLAKE2s-256 is used only where a call is one compression after the precomputed seed block (F and H).
- Calls over more blocks use BLAKE2b-512 (T over 18 and 53 nodes, the digest stages, and the keyed derivations).

None of this is checked by the security theorems against the idealized B6.

**The concrete B6 (B6-C).**

- **Model.** The four oracles of [the random-oracle declaration](assumptions.md#the-random-oracle-declaration) are replaced by two ideal compression functions: random functions of (chaining value, block, counter, flags) for BLAKE2s and BLAKE2b. Keyed BLAKE2b differs only in its parameter block.
- **Statement.** One lemma per role: the role, composed from compressions exactly as `Surface/Blake2.lean` composes them, is a random oracle up to a stated loss.
  - **F and H:** no loss. Each is one compression over a chaining value that does not depend on the input, and the map from input to block is injective (ENC3).
  - **T and the BLAKE2b stages:** a loss of about $q^2/2^{513}$.
  - **Digit hash G:** a separate argument (RB-B6).

With B6-C, the hash rule of spec section 3 becomes a checked hypothesis of the security theorem rather than a remark. This is the one place where the choice between BLAKE2s and BLAKE2b is verified.

B6-C starts only after the custody and regular theorems are proven against the idealized B6. It changes `Surface/Oracle.lean` and the proofs below the ROM line, and nothing above it.
