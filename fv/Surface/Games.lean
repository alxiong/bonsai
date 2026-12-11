import Surface.Oracle
import Surface.Spec.KeyGen
import Surface.Spec.Sign
import Surface.Spec.Verify
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# Games

The adversary type, query counting, and the EU-CMA experiment.

Plan: `fv/plans/goals.md` (cost model); definition D1 of `fv/sphincs-roadmap.typ`.

The security statements of `Surface/Statements.lean` bound the probability that an adversary
wins the experiment of this file. What the theorems claim is therefore exactly what this file
says winning is, and what it lets the adversary do.

The experiment is single-key existential unforgeability under chosen-message attack (D1) for the
byte-level interface of the specification, in the random-oracle model of `Surface/Oracle.lean`:

- **Key.** `K` (40 bytes) and the public seed `S` (20 bytes) are uniform and independent, and the
  key is `keyGen` of them. There is one key, so its public seed is its own.
- **Adversary.** It receives the 40 public-key bytes `S || PK.root`, the bytes that `verify`
  takes. It may sample uniformly, query the hash oracles, and query a signing oracle on messages
  of its choice. It outputs a message and a signature, both as byte strings.
- **Signing oracle.** A query `M` is answered by the specification's `sign` under the key: the
  7,812 signature bytes, or `none` when a counter search is exhausted (spec section 5). The signer
  is the specification itself, so it uses the smallest qualifying counters.
- **Winning.** The adversary wins if `verify` accepts its output under the public key and its
  message was never a signing query, whether that query was answered or not.
- **Oracles.** Key generation, the signing oracle, the adversary and the final verification all
  query the same hash oracles. `advantage` answers them with a lazily sampled random oracle
  (VCVio's `OracleSpec.romImpl`) that starts with an empty table.

**What winning means.** The freshness check is on the message: a new signature on a message that
was a signing query is not a win. This is existential unforgeability, the goal of
`docs/security.md`, and not strong unforgeability. The forgery is checked by the byte-level
`verify`, whose instance at BLAKE2 the Rust verifier is proven to compute, so any pair of byte
strings that verification accepts counts. The adversary attacks one key; the statements make no
multi-key claim.

**Cost model.** `Adversary.QueryBound A q qs` says: on every execution path, the adversary's
program followed by the verification of its output makes at most `q` hash-oracle queries, and the
adversary makes at most `qs` signing queries. So `q` includes the hashes needed to verify the
forgery (`fv/plans/goals.md`). The hash queries that key generation and the signing oracle make are
not counted, and uniform sampling is free. Every query counts, repeated ones included, so `q` is
also a bound on the number of distinct queries. An adversary that repeats queries can remember the
answers instead; this file does not formalize that step.

**Relation to VCVio.** `experiment` has the shape of VCVio's
`SignatureAlg.unforgeableExperiment`: key generation, a run of the adversary against a logged
signing oracle (`OracleComp.runWithLoggedOracle`), verification and the freshness check. It is
written out here because Bonsai's signer can fail and verification takes bytes: as a
`SignatureAlg` the signature type would be `Option Bytes` for forgeries too. `ROM/Bridge.lean`
proves that `experiment` equals that instance of VCVio's experiment. `Adversary.QueryBound` differs
from VCVio's `RomQueryBound` in that it also counts the verification of the output.

**Other uses of the experiment.** `Statements.advantageAt` runs the same `experiment` with every
hash query answered by a fixed hash family instead of a random oracle (the standard-model
statement T6-B). `Surface/Compression.lean` repeats the experiment with the hash oracles replaced
by two ideal compression functions, and reuses the signing-oracle interface `signSpec`.
-/

open OracleSpec OracleComp ENNReal

namespace Surface.Games

open Spec Oracle

/-- The oracles of the experiment: uniform sampling (`unifSpec`) and the hash oracles. -/
abbrev gameSpec := unifSpec + hashSpec

/-- The signing oracle: a message is answered with signature bytes, or with `none` for failure. -/
abbrev signSpec : OracleSpec Bytes := Bytes →ₒ Option Bytes

/-- An adversary: from the public-key bytes it outputs a message and signature bytes, using
uniform sampling, the hash oracles and the signing oracle. -/
structure Adversary where
  main (pk : Bytes) : OracleComp (gameSpec + signSpec) (Bytes × Bytes)

/-- The signing oracle of the key `sk`: the specification's `sign` against the hash oracles, with
the signature encoded. `none` is an exhausted counter search. -/
def signingOracle (sk : SecretKey) : QueryImpl signSpec (OracleComp gameSpec) :=
  ⟨fun M => do return (← sign Hashes.oracle sk M).map Signature.encode⟩

/-- The EU-CMA experiment for a key of mode `mode`. It returns whether the adversary wins. The
secret `K` of key generation is the master key of 40 uniform bytes. `signed` is the log of the
signing queries with their answers. -/
def experiment (mode : Mode) (A : Adversary) : OracleComp gameSpec Bool := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk ← keyGen Hashes.oracle ⟨K⟩ S mode
  let pk := sk.publicKey.encode
  let ((M, sig), signed) ← runWithLoggedOracle (signingOracle sk) (A.main pk)
  let valid ← verify Hashes.oracle pk M sig
  return valid && !signed.wasQueried M

/-- The EU-CMA advantage: the probability that the adversary wins when the hash oracles are
lazily sampled random oracles, starting from the empty table. -/
noncomputable def advantage (mode : Mode) (A : Adversary) : ℝ≥0∞ :=
  Pr{let win ← (simulateQ hashSpec.romImpl (experiment mode A)).run' ∅}[win = true]

/-! ## Query counting -/

/-- Whether a query of the adversary goes to the hash oracles. -/
def isHashQuery : (gameSpec + signSpec).Domain → Bool
  | .inl (.inr _) => true
  | _ => false

/-- Whether a query of the adversary goes to the signing oracle. -/
def isSignQuery : (gameSpec + signSpec).Domain → Bool
  | .inr _ => true
  | _ => false

/-- The adversary's program followed by the verification of its output under `pk`. Its hash
queries are the adversary's cost. -/
def Adversary.forgeAndVerify (A : Adversary) (pk : Bytes) :
    OracleComp (gameSpec + signSpec) Bool := do
  let (M, sig) ← A.main pk
  verify Hashes.oracle pk M sig

/-- The adversary has cost at most `q` and makes at most `qs` signing queries, for every public
key and on every execution path. Repeated queries count each time. -/
structure Adversary.QueryBound (A : Adversary) (q qs : ℕ) : Prop where
  /-- At most `q` hash queries, including those that verify the output. -/
  hash : ∀ pk, IsQueryBoundP (A.forgeAndVerify pk) (isHashQuery · = true) q
  /-- At most `qs` signing queries. -/
  sign : ∀ pk, IsQueryBoundP (A.main pk) (isSignQuery · = true) qs

end Surface.Games
