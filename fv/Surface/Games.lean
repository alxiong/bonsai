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
adversary makes at most `qs` signing queries. The hash queries that key generation and the
signing oracle make are not counted, and uniform sampling is free. Every query counts, repeated
ones included, so `q` is also a bound on the number of distinct queries. An adversary that
repeats queries can remember the answers instead; this file does not formalize that step.

**The convention on `q`.** The cost `q` includes the hash queries that verify the forgery
(`Adversary.forgeAndVerify`, `fv/plans/goals.md`). This is the standard assumption of proofs in
the random-oracle model, made without loss of generality: the adversary has itself made the hash
queries that check its forgery. It is the reason why the release bounds have `c₀ = 0`.

- An adversary that outputs a forgery without verifying it is covered. If its program makes at
  most `q'` hash queries, its cost is at most `q' + V`, where `V` is the largest number of hash
  queries of one verification, and the bounds apply with `q = q' + V`.
- `V = 656`: 2 for the two digest stages; 199 for FORS (a leaf and ten parents in each of the
  eighteen trees, and one call of T); and 149, 149 and 157 for the three layers (the digit hash,
  139 chain steps, one call of T, and 8, 8 and 16 parents). The chain steps are `53 · 7 − 232`:
  each of the 53 chains advances from its digit to step 7, and the digits of a qualifying digit
  hash sum to 232. This is a count of the hash calls of `Surface/Spec/Verify.lean`. It is not a
  theorem of the development, and no statement depends on it.
- The generic bounds of `fv/sphincs-roadmap.typ` (T7) follow another convention. They have the
  form `(q + 1) / 2^n`, where `q` counts the adversary's queries only and the 1 is the final
  output point of one reduction. In the proofs of the release theorems every hash query of the
  verification can hit a target, so the verification is counted in full, inside `q`.

## Reading the definitions

`Surface/Oracle.lean` explains the notions of VCVio that the definitions use: an oracle
interface (`OracleSpec`), a program with oracle access (`OracleComp`), a handler (`QueryImpl`)
and the run of a program with a handler (`simulateQ`).

**The queries of the adversary.** The adversary is a program over the interface
`gameSpec + signSpec`, which is `(unifSpec + hashSpec) + signSpec`. Each of its queries has one
of three forms:

| Query | Where it goes |
| --- | --- |
| `.inl (.inl t)` | uniform sampling |
| `.inl (.inr p)` | the hash oracle, at the point `p` |
| `.inr M` | the signing oracle, for the message `M` |

`isHashQuery` is true of the queries of the second form and `isSignQuery` of those of the third.
They are the two predicates of the cost model.

**How signing queries are answered and recorded.** A handler `QueryImpl spec m` answers each
query of `spec` by a computation in `m`.

- `signingOracle sk` is the handler of `signSpec` for the key `sk`. It answers the message `M`
  by running `sign Hashes.oracle sk M`. That is a program over `gameSpec`: the signer queries the
  same hash oracles as everyone else.
- `runWithLoggedOracle (signingOracle sk) (A.main pk)` runs the adversary. Its uniform samples
  and its hash queries pass through to the oracles of the experiment, and each signing query is
  answered by `signingOracle sk`. The run returns the adversary's output together with the log
  `signed`: the list of the signing queries with their answers, in order.
- `signed.wasQueried M` says whether the message `M` occurs as a query in the log. The
  experiment returns `valid && !signed.wasQueried M`: the forgery verifies and its message is
  fresh.

**The advantage.** `advantage mode A` is the probability that `A` wins, taken over the uniform
key (`K` and `S`), the random oracle and the adversary's own coins. Its definition reads from
the inside out:

- `experiment mode A` is a program of type `OracleComp gameSpec Bool`: it makes uniform samples
  and hash queries, and returns whether the adversary wins.
- `simulateQ hashSpec.romImpl …` replaces every hash query by lazy sampling: a new point gets a
  fresh uniform answer, and a point that was asked before gets the answer it got then. Uniform
  samples are passed on. The result has type `StateT hashSpec.QueryCache ProbComp Bool`: a
  probabilistic computation whose state is the table of the oracle's answers so far.
- `.run' ∅` starts that computation from the empty table and keeps only its result, a
  `ProbComp Bool`. The variant `.run ∅` would return the final table as well.
- `Pr{let win ← …}[win = true]` is the probability of the event `win = true` when `win` is
  drawn from that computation. It is a number in `[0, 1]`, of type `ℝ≥0∞`.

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
lazily sampled random oracles, starting from the empty table. The probability is over the key,
the answers of the oracles and the adversary's uniform samples. -/
noncomputable def advantage (mode : Mode) (A : Adversary) : ℝ≥0∞ :=
  Pr{let win ← (simulateQ hashSpec.romImpl (experiment mode A)).run' ∅}[win = true]

/-! ## Query counting -/

/-- Whether a query of the adversary goes to the hash oracles: the queries `.inl (.inr p)`. -/
def isHashQuery : (gameSpec + signSpec).Domain → Bool
  | .inl (.inr _) => true
  | _ => false

/-- Whether a query of the adversary goes to the signing oracle: the queries `.inr M`. -/
def isSignQuery : (gameSpec + signSpec).Domain → Bool
  | .inr _ => true
  | _ => false

/-- The adversary's program followed by the verification of its output under `pk`. Its hash
queries are the adversary's cost: by convention the cost of an adversary includes the hash
queries that verify its forgery, as if the adversary had checked the forgery itself. This is the
standard assumption of random-oracle proofs and loses no generality. The release bounds
therefore have `c₀ = 0`; for an adversary that does not verify, they apply with `q + V` in place
of `q`, where `V = 656` is the largest number of hash queries of `verify` (module docstring). -/
def Adversary.forgeAndVerify (A : Adversary) (pk : Bytes) :
    OracleComp (gameSpec + signSpec) Bool := do
  let (M, sig) ← A.main pk
  verify Hashes.oracle pk M sig

/-- The adversary has cost at most `q` and makes at most `qs` signing queries, for every public
key and on every execution path. Repeated queries count each time.

`IsQueryBoundP oa p n` reads: on every possible execution path of the program `oa`, that is, for
all answers that its queries can get, at most `n` of its queries satisfy the predicate `p`.
Queries that do not satisfy `p` are not limited. The two fields use it with the predicates
`isHashQuery` and `isSignQuery`. -/
structure Adversary.QueryBound (A : Adversary) (q qs : ℕ) : Prop where
  /-- At most `q` hash queries, including those that verify the output. -/
  hash : ∀ pk, IsQueryBoundP (A.forgeAndVerify pk) (isHashQuery · = true) q
  /-- At most `qs` signing queries. -/
  sign : ∀ pk, IsQueryBoundP (A.main pk) (isSignQuery · = true) qs

end Surface.Games
