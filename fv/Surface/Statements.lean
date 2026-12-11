import Surface.Games
import Surface.Assumptions

/-!
# Statements

The release statements (the custody and regular bounds) and the other headline statements, as
`def … : Prop`.

Plan: `fv/plans/layout.md` (statements first); `fv/plans/goals.md` (security level).

This file says what the development claims. Each release theorem has as its type one of the
definitions here, or of `Surface/Compression.lean`, applied to explicit constants (`Audit.lean`).
A reviewer reads the claim here and the constants in one line, without opening a proof, and the
claim cannot drift when a proof changes.

- `securityBits` is the security parameter, 160.
- `Bound mode c c₀ η` is the EU-CMA bound of `fv/plans/goals.md` for a key mode, with the
  constants `c`, `c₀` and the lower-order term `η` as parameters.
- `LowerOrder mode η` is the condition on `η`: at most `2^-160` up to `2^160` hash queries.
- `SecurityLevel mode c c₀ η` is both, for finite constants `c` and `c₀`: the mode has security
  level `160 − log₂ c`. `CustodyBound` and `RegularBound` are its two instances.
- `Complete mode` is completeness of the specification, for arbitrary hash functions.

The constants are parameters, not definitions of this file. A release theorem states
`CustodyBound c c₀ η` at the values that the proof establishes, so the definitions here do not
change when the values do.

**The security claim.** The experiment is single-key EU-CMA at the byte level in the random-oracle
model (`Surface/Games.lean`, `Surface/Oracle.lean`). An adversary's cost `q` is its number of
hash queries, repeated ones included, together with those that verify its forgery, and `qs` is
its number of signing queries, within the signing budget of the mode (`signingBudget` in
`Surface/Assumptions.lean`: `2^21` regular, `2^28` custody). The claim is that the advantage is
at most `c · q / 2^160` up to a lower-order term: a forger that succeeds with probability close
to 1 needs about `2^160 / c` hash queries, so the key mode has a security level of
`160 − log₂ c` bits, against the 160-bit target of the specification.

**The security parameter.** The number 160 is `securityBits = 8 · nodeBytes`, the bits of a
node: one hash query hits a given node with probability `2^-160`. `Bound` and `LowerOrder` are
written with `2 ^ securityBits`, and so is `BoundC` of `Surface/Compression.lean`. The
docstrings write 160, and so do the constants of the release theorems, which are numerals: the
summand `2/2^160` of `c` is the number that the proof reaches.

**Reading a release statement.** `CustodyBound c c₀ η` says: for every adversary within the
resources, `advantage ≤ c · (q + c₀) / 2^160 + η q qs`, and `η q qs ≤ 2^-160` whenever
`q ≤ 2^160`. Its content is in the values of `c` and `c₀`:

- `c` and `c₀` have type `ℝ≥0`, so neither is infinite. `Bound` takes them in `ℝ≥0∞`, where
  `c = ⊤` makes the bound hold for every scheme.
- The bound says nothing once `c · (q + c₀) ≥ 2^160`, since an advantage is at most 1. A
  statement with `c · c₀ ≥ 2^160` is true of every scheme.
- `η` is an arbitrary function, and `LowerOrder` is the only condition on it. `Bound` alone, with
  `η` unconstrained, holds for every scheme (take `η = 1`), and so it is not a release
  statement.

**The release theorems** (`Audit.lean`, each checked by `#release`). All have `c₀ = 0`, because
the cost `q` counts the hash queries that verify the forgery (the convention of
`Surface/Games.lean`, which also says how the bounds apply to an adversary that does not
verify). The form keeps `c₀` for the compositional finish: there the generic bounds have the
form `(q + 1) / 2^n`, with `q` the adversary's queries only, and give `c₀ = 1`
(`Numerics.Num3C`). The six security theorems of the random-oracle model:

| Theorem | Statement | `c` | `160 − log₂ c` |
| --- | --- | --- | --- |
| `custody_release` | `CustodyBound` | `41/8 + 2/2^160` | about 157.64 |
| `regular_release` | `RegularBound` | `109/16 + 2/2^160` | about 157.23 |
| `custody_release_shared` | `CustodyBound` | `25/8 + 2/2^160` | about 158.36 |
| `regular_release_shared` | `RegularBound` | `59/16 + 2/2^160` | about 158.12 |
| `custody_release_shared_prf` | `CustodyBound` | `17/8 + 2/2^160` | about 158.91 |
| `regular_release_shared_prf` | `RegularBound` | `45/16 + 2/2^160` | about 158.51 |

**How the bounds are proven: three finishes.** Every proof runs one game sequence, the hops of
T6 with Bonsai's hops inserted (`fv/plans/proof-direct.md`). A hop is lost only on a bad event:
a collision of F, H or T at an honest node, a digit-hash match, a query keyed by K, SK.seed or
SK.prf (a guess of the key), a preimage of a hidden chain value, of an unrevealed FORS secret or
of a derived sibling, a digest covered by the revealed FORS secrets, or an exhausted counter
search. The finishes differ in how they bound these events:

```
direct         event classes → a ROM bound for each, against all q queries → sum
shared budget  target hits   → one potential, each query charged once      → + other kinds
compositional  events        → reductions to notions, no oracle            → generic bounds
```

- **Direct** (`custody_release`, `regular_release`). Each class of events is bounded in the ROM
  on its own, against the full budget of `q` queries, and the bounds are added. In the ROM an
  honest value that the adversary has not seen is a fresh uniform string, the answer to every
  query is uniform, and the address in every input makes a query relevant to at most one honest
  target. So a query hits with probability about `2^-160`, a class costs about `q / 2^160`, and
  `c` is about the number of classes: `41/8` (custody), `109/16` (regular).
- **Shared budget** (`*_release_shared`, `*_release_shared_prf`). The sum counts a query once in
  each class, yet its one uniform answer hits a target in at most one way. This finish charges
  each query once across the target hits (the collisions of F, H and T, the digit-hash match,
  the preimage of a derived sibling) and the randomizers: one potential, which each query
  raises by its probability of a hit, bounds them together by about `q / 2^160`. Events of
  another kind stay added: the hidden inputs (a query whose input is a hidden value, which the
  same query can make while its answer collides) and the covered digests. Custody keys have
  `17/8 = 1 + 1 + 1/8`: the shared budget, the hidden inputs, the covered digests. Regular keys
  have `45/16 = 25/16 + 1 + 1/4`: their signer searches its randomizers (about 512 candidates
  per signature), and the bound `q / (2^160 − (q + 2^32))` of that search is at most
  `25/16 · q / 2^160` wherever the whole bound is below 1. The `_shared` pair keeps the query
  keyed by SK.prf on a budget of its own; the `_shared_prf` pair puts it on the shared budget. A
  provisional generic-attack estimate gives `c ≥ 1.93` for every bound of this form, so at most
  about 159.05 bits; `c ≤ 2` is a research target.
- **Compression model** (`custody_releaseC`, `regular_releaseC`). The constants of `_shared_prf`,
  with BLAKE2 built from two ideal compression functions, the cost counted in compressions and
  the loss of that step added to `η` (`Surface/Compression.lean`).
- **Compositional** (T6-B: `t6b_custody`, `t6b_regular`, not release statements). In place of the
  ROM, each event but the exhausted search is bounded by the advantage of an explicit adversary,
  built from the forger, against a notion of a tweakable hash (`Surface/Notions.lean`): an
  inequality between advantages for every hash family, with no random oracle
  (`StandardModel`). A number needs generic bounds for the notions (T7-B, deferred); classically
  they would give `c = 153/8` (custody) and `81/4` (regular) with `c₀ = 1`, about 155.7 bits.
  The value of T6-B is its shape: the modular statement of the literature, for every hash family
  that meets the notions, and the one that carries over to quantum statements. A QROM statement
  is future work along this route: T6-B with quantum generic bounds for the notions.

The numbers of the release theorems are upper bounds on the advantage of a forger against a
single key in the classical ROM; the best proven levels are about 158.91 bits (custody) and
158.51 bits (regular).

**The lower-order term** of the six theorems is

- custody: `η q qs = 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`;
- regular: `η q qs = 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`.

The first summand bounds the exhausted counter searches; the others are the terms of the 512-bit
first digest stage I, where a regular key tries up to `2^32` randomizers per signature. The
summand `2/2^160` of `c` accounts for two key-guess terms `q / 2^320`, each at most
`2^-160 · q / 2^160`. The release theorems
`custody_releaseC` and `regular_releaseC` state the same bounds in the compression model
(`Surface/Compression.lean`), and `completeness` states `Completeness`: nine release theorems in
all.

**Completeness.** `Complete mode` says that every signature that `sign` produces under a key of
`keyGen` is accepted by `verify`, at the byte level, for every deterministic hash family, not
only BLAKE2. Signing may return `none` (an exhausted counter search); the statement is about the
signatures it does produce. `Completeness` is both modes.

**The standard model.** `StandardModel mode bound` is the form of T6-B: for every hash family
`H` and every adversary, the advantage in the experiment of `Surface/Games.lean` with every hash
query answered by `H` (`advantageAt`) is at most `bound H A`. It is not a release statement: it
holds with `bound = 1`, and its content is the bound, a sum of advantages against the notions of
`Surface/Notions.lean` for explicit adversaries plus the probability of an exhausted search.
`t6b_custody` and `t6b_regular` in `Audit.lean` state it.

The refinement statement for the Rust verifier (`verify_refines`) mentions extracted Rust code and
lives in the separate package `fv/Refinement/`.

This file imports the oracle declaration through `Surface/Games.lean`. The standard-model modules
(`Roadmap/`, `Bonsai/`) therefore do not import it (ROM line, `fv/plans/review-guide.md`): the
theorem `Complete mode` is stated in a module below the ROM line or in `Audit.lean`, from the
completeness proof of `Bonsai/Functional.lean`.
-/

open ENNReal NNReal

namespace Surface.Statements

open Spec Games

/-! ## Security -/

/-- The security parameter in bits: the bits of a node, `8 · 20 = 160`. The bounds are stated
relative to `2 ^ securityBits`, the number of values of a node. -/
def securityBits : ℕ := 8 * nodeBytes

/-- The EU-CMA bound for a key of mode `mode`. For every adversary of cost at most `q`
(`Adversary.QueryBound`: hash queries, including the verification of its output) that makes at
most `qs` signing queries, with `qs` within the signing budget (`signingBudget`),

  advantage ≤ c · (q + c₀) / 2^160 + η q qs,

where `2^160` is `2 ^ securityBits`.

The premises are the signing budget and the adversary's resources, and nothing else
(`Surface/Assumptions.lean` lists everything that the statement assumes). -/
def Bound (mode : Mode) (c c₀ : ℝ≥0∞) (η : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Adversary) (q qs : ℕ), qs ≤ signingBudget mode → A.QueryBound q qs →
    advantage mode A ≤ c * (q + c₀) / 2 ^ securityBits + η q qs

/-- The lower-order term `η` is at most `2^-160` for up to `2^160` hash queries and every number
of signing queries within the budget, with 160 written as `securityBits`. -/
def LowerOrder (mode : Mode) (η : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ q qs : ℕ, q ≤ 2 ^ securityBits → qs ≤ signingBudget mode → η q qs ≤ 1 / 2 ^ securityBits

/-- A key of mode `mode` has security level `160 − log₂ c` (`fv/plans/goals.md`): the bound holds
with finite constants `c`, `c₀` and a lower-order term `η` that is at most `2^-160`. -/
def SecurityLevel (mode : Mode) (c c₀ : ℝ≥0) (η : ℕ → ℕ → ℝ≥0∞) : Prop :=
  Bound mode c c₀ η ∧ LowerOrder mode η

/-- The custody release statement, at finite constants `c`, `c₀` and lower-order term `η`. -/
def CustodyBound (c c₀ : ℝ≥0) (η : ℕ → ℕ → ℝ≥0∞) : Prop := SecurityLevel .custody c c₀ η

/-- The regular release statement, at finite constants `c`, `c₀` and lower-order term `η`. -/
def RegularBound (c c₀ : ℝ≥0) (η : ℕ → ℕ → ℝ≥0∞) : Prop := SecurityLevel .regular c c₀ η

/-! ## Functional correctness -/

/-- Completeness for a key of mode `mode`, for arbitrary hash functions `H`: every signature that
`sign` produces under a key from `keyGen` is accepted by `verify`, at the byte level, under the
public key of that key. Signing may end without a signature (`none`); the statement is about the
signatures it produces. -/
def Complete (mode : Mode) : Prop :=
  ∀ (H : Hashes Id) (K : MasterKey) (S : Node) (M : Bytes) (sig : Signature),
    let sk := (keyGen H K S mode).run
    (sign H sk M).run = some sig → (verify H sk.publicKey.encode M sig.encode).run = true

/-- Completeness in both key modes. -/
def Completeness : Prop := ∀ mode : Mode, Complete mode

/-! ## The standard model (T6-B) -/

section StandardModel

open OracleSpec OracleComp

/-- The hash oracles answered by the hash family `H`: the answer at a point is the value of its
primitive. -/
def tableOf (H : Hashes Id) : QueryImpl Oracle.hashSpec Id := ⟨fun point => H.query point⟩

/-- The EU-CMA advantage against a fixed hash family `H`, for a key of mode `mode`: the
probability that the adversary wins the experiment of `Surface/Games.lean` when uniform sampling
is passed on and every hash query, of key generation, of the signing oracle, of the adversary and
of the final verification, is answered by `H`. No random oracle is involved: `H` is an arbitrary
function. -/
noncomputable def advantageAt (H : Hashes Id) (mode : Mode) (A : Adversary) : ℝ≥0∞ :=
  Pr{let win ← simulateQ (unifFwdAnswerImpl (tableOf H)) (experiment mode A)}[win = true]

/-- **T6-B, the form of the statement.** For every hash family `H` and every adversary `A`, the
EU-CMA advantage against `H` is at most `bound H A`.

The content of a theorem of this form is its `bound`. In T6-B it is a sum of advantages against
the notions of `Surface/Notions.lean`, each for an explicit adversary that is a function of `H`
and `A`, plus the probability of an exhausted counter search. The statement holds for every
scheme with `bound = 1`, and with adversaries that are only claimed to exist: a reader checks the
bound and the definitions of the adversaries in the line that states the theorem. -/
def StandardModel (mode : Mode) (bound : Hashes Id → Adversary → ℝ≥0∞) : Prop :=
  ∀ (H : Hashes Id) (A : Adversary), advantageAt H mode A ≤ bound H A

end StandardModel

end Surface.Statements
