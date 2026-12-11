import Surface.Statements
import Bonsai.Functional
import Roadmap.Attr
import Roadmap.L1
import Roadmap.L2
import Roadmap.Chain
import Roadmap.L3
import Roadmap.L4
import Roadmap.L5
import Roadmap.Counts
import Roadmap.T1
import Roadmap.T2
import Roadmap.T8Proof
import Roadmap.L6
import Bonsai.Collection
import Bonsai.WotsBound
import Bonsai.T6BKeys
import Bonsai.T6BCountsOpen
import ROM.T6B
import ROM.T7B
import Bonsai.Enc
import Bonsai.Ots
import Bonsai.L1_wotsC
import Bonsai.L3P
import Bonsai.Extraction
import Bonsai.Prob
import Numerics.Num1
import Numerics.Num2
import Numerics.Num3
import ROM.Collision
import Bonsai.Classify
import Bonsai.Leakage
import ROM.CollisionBound
import ROM.Direct
import ROM.Exhaustion
import ROM.Digit
import ROM.CoverageBound
import ROM.CoverageRegularBound
import ROM.LeakageCount
import ROM.HiddenBound
import ROM.Assembly
import ROM.SharedAssembly
import ROM.SharedPrfAssembly
import ROM.B6CDigit
import ROM.B6CRoles
import ROM.B6CBlake2
import ROM.B6CSim
import ROM.B6CFinal

/-!
# Audit

The release theorems, the axiom audit and the advisory roadmap report.

Plan: `fv/plans/review-guide.md` (CI); `fv/plans/layout.md` (statements first, axiom policy).

- `#release thm : Statement` is gating check 2 of the CI plan. It elaborates `Statement` and fails
  unless all of the following hold:
  - (a) `Statement` is a proposition whose head is one of the release statements
    (`releaseStatements`: `Completeness`, `CustodyBound` and `RegularBound` of the module
    `Surface.Statements`, and `CustodyBoundC` and `RegularBoundC` of the module
    `Surface.Compression`, each declared in its module), applied to closed arguments (no free
    variables, metavariables or `sorryAx`); `thm` is a theorem whose declared type has the same
    head constant and is definitionally equal to `Statement` at reducible transparency. The
    other definitions of the two modules are parts of these and are not accepted: `Bound` and
    `BoundC` without `LowerOrder` hold for every scheme with `η = 1`, and with an infinite
    constant;
  - (b) `thm` has no hypotheses of its own: it has no universe parameters and its declared type
    is not a `∀` or an implication. The premises of a release statement, the signing budget
    and the adversary's resources, are inside the `Surface.Statements` definition, and
    `Surface/Assumptions.lean` lists everything that a release statement assumes;
  - (c) every axiom that `thm` depends on (`Lean.collectAxioms`) is `propext`,
    `Classical.choice` or `Quot.sound`. This excludes `sorryAx`, every `axiom` of the project,
    and the auxiliary axioms that `native_decide` adds in Lean v4.36
    (`<decl>._native.native_decide.ax_…`, which replace the earlier `Lean.ofReduceBool`).

  On success it logs one info line `release: thm : Statement — axioms: …`. On failure it reports
  every failed check in one error, which fails the build.
- The release theorems: `completeness` (both key modes), then the security theorems of the
  direct finish, of the shared-budget finish, and of the shared-budget finish with the query
  keyed by SK.prf, and the security theorems of the compression model (B6-C). The finishes
  bound the bad events of one game sequence in different ways; the section "How the bounds are
  proven: three finishes" of the module docstring of `Surface/Statements.lean` explains them
  and the compositional finish (T6-B, in a section below).
- `#roadmap_report` (`Roadmap/Attr.lean`), at the end. It sees the tags of the modules that this
  file imports.
-/

namespace Audit

open Lean Elab Command Meta

/-- The axioms that a release theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The release statements, each with the module that declares it: the definitions of
`Surface.Statements` and `Surface.Compression` that a release theorem may state. `Bound`,
`LowerOrder`, `SecurityLevel`, `Complete`, `BoundC` and `SecurityLevelC` are their parts. -/
def releaseStatements : List (Name × Name) :=
  [(``Surface.Statements.Completeness, `Surface.Statements),
    (``Surface.Statements.CustodyBound, `Surface.Statements),
    (``Surface.Statements.RegularBound, `Surface.Statements),
    (``Surface.Compression.CustodyBoundC, `Surface.Compression),
    (``Surface.Compression.RegularBoundC, `Surface.Compression)]

/-- The module in which `c` is declared, if it is imported. -/
def moduleOf? (env : Environment) (c : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? c
  env.header.moduleNames[idx.toNat]?

/-- A comma-separated list of names. -/
def names (ns : Array Name) : String := ", ".intercalate (ns.toList.map toString)

/-- `#release thm : Statement` checks that `thm` is a closed proof of `Statement`, a release
statement of `Surface.Statements` applied to closed arguments, and that `thm` depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. It fails unless all checks pass. -/
syntax (name := release) "#release " ident " : " term : command

@[command_elab release]
def elabRelease : CommandElab := fun stx => do
  let thmStx : Ident := ⟨stx[1]⟩
  let stmtStx : Term := ⟨stx[3]⟩
  liftTermElabM do
    let thm ← realizeGlobalConstNoOverloadWithInfo thmStx
    let env ← getEnv
    let some info := env.find? thm | throwError "unknown constant {thm}"
    let mut errors : Array MessageData := #[]
    -- The statement.
    let stmt ← Term.elabTerm stmtStx (some (mkSort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    let stmt ← instantiateMVars stmt
    let head? := stmt.consumeMData.getAppFn.constName?
    match head? with
    | none =>
      errors := errors.push m!"(a) the statement {stmt} is not an application of a constant"
    | some head =>
      match releaseStatements.lookup head with
      | none =>
        errors := errors.push
          m!"(a) the head {.ofConstName head} of the statement is not one of the release statements {names (releaseStatements.map (·.1)).toArray}"
      | some mod =>
        unless moduleOf? env head == some mod do
          errors := errors.push
            m!"(a) the head {.ofConstName head} of the statement is not declared in {mod}"
    if stmt.hasFVar || stmt.hasMVar || stmt.hasSorry then
      errors := errors.push
        m!"(a) the arguments of the statement {stmt} are not closed (free variables, metavariables or sorryAx)"
    unless ← isProp stmt do
      errors := errors.push m!"(a) the statement {stmt} is not a proposition"
    -- The theorem.
    unless info matches .thmInfo _ do
      errors := errors.push m!"(a) {.ofConstName thm} is not a theorem"
    unless info.levelParams.isEmpty do
      errors := errors.push m!"(b) {.ofConstName thm} has universe parameters {info.levelParams}"
    let ty := info.type.consumeMData
    if ty.isForall then
      errors := errors.push m!"(b) {.ofConstName thm} has hypotheses of its own: its type is {ty}"
    else if ty.getAppFn.constName? != head? then
      errors := errors.push m!"(a) the type {ty} of {.ofConstName thm} does not have the head of the statement {stmt}"
    else if info.levelParams.isEmpty && !stmt.hasMVar then
      unless ← withReducible (isDefEq ty stmt) do
        errors := errors.push
          m!"(a) the type {ty} of {.ofConstName thm} is not the statement {stmt} at reducible transparency"
    -- The axioms.
    let axioms ← collectAxioms thm
    let bad := axioms.filter (!allowedAxioms.contains ·)
    unless bad.isEmpty do
      errors := errors.push m!"(c) {.ofConstName thm} depends on axioms outside {names allowedAxioms.toArray}: {names bad}"
    unless errors.isEmpty do
      throwError (m!"release check failed for {.ofConstName thm}:" ++
        MessageData.joinSep (errors.toList.map (m!"\n- " ++ ·)) "")
    logInfo m!"release: {.ofConstName thm} : {stmt} — axioms: {names axioms}"

/-! ## Completeness -/

/-- Completeness of the specification in both key modes, for arbitrary hash functions: the bytes
of every signature that `sign` produces under a key of `keyGen` are accepted by `verify` under the
public key. From `Bonsai.Functional.verify_sign`. -/
@[roadmap "FUNC"]
theorem completeness : Surface.Statements.Completeness :=
  fun mode H K S M sig h => Bonsai.Functional.verify_sign H K S mode M sig h

#release completeness : Surface.Statements.Completeness

/-! ## Security

`custody_release` and `regular_release` are the security theorems of the two key modes
(`ROM/Assembly.lean`), with the constants written out. `custody_release_shared` and
`regular_release_shared` are the same statements at the smaller constants of the shared-budget
finish (`ROM/SharedAssembly.lean`), and `custody_release_shared_prf` and
`regular_release_shared_prf` at those of that finish with the query keyed by SK.prf on the shared
budget (`ROM/SharedPrfAssembly.lean`). How the finishes differ: `Surface/Statements.lean`, "How
the bounds are proven: three finishes". -/

open ENNReal NNReal ROM in
/-- **Security of custody keys.** In the classical random-oracle model, for a single custody key
and every adversary that makes at most `q` hash queries, including those that verify its output,
and at most `qs ≤ 2^28` signing queries, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`, `c = 41/8 + 2 / 2^160`.

The last three terms are together at most `2^-160` for `q ≤ 2^160`. The constant `c` is about
5.125, so the security level `160 − log₂ c` is about 157.64 bits. -/
theorem custody_release : Surface.Statements.CustodyBound (41 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 := by
  have hE : exhaustionBits = 1496310 := rfl
  have h := custodyBound
  rw [hE] at h
  exact h

#release custody_release : Surface.Statements.CustodyBound (41 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
  2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513

open ENNReal NNReal ROM in
/-- **Security of regular keys.** In the classical random-oracle model, for a single regular key
and every adversary that makes at most `q` hash queries, including those that verify its output,
and at most `qs ≤ 2^21` signing queries, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`,
  `c = 109/16 + 2 / 2^160`.

The last three terms are together at most `2^-160` for `q ≤ 2^160`. The constant `c` is about
6.8125, so the security level `160 − log₂ c` is about 157.23 bits. -/
theorem regular_release : Surface.Statements.RegularBound (109 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
      ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 := by
  have hE : exhaustionBits = 1496310 := rfl
  have h := regularBound
  rw [hE] at h
  exact h

#release regular_release : Surface.Statements.RegularBound (109 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
  2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513

open ENNReal NNReal ROM in
/-- **Security of custody keys, shared budget.** The statement of `custody_release` with
`c = 25/8 + 2 / 2^160`: for a single custody key and every adversary that makes at most `q` hash
queries, including those that verify its output, and at most `qs ≤ 2^28` signing queries, the
EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`, `c = 25/8 + 2 / 2^160`.

The collisions of F, H and T, the digit-hash collision and the guessed randomizers are charged to
one query budget. The constant `c` is about 3.125, so the security level `160 − log₂ c` is about
158.36 bits. -/
theorem custody_release_shared :
    Surface.Statements.CustodyBound (25 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 := by
  have hE : exhaustionBits = 1496310 := rfl
  have h := custodyBoundShared
  rw [hE] at h
  exact h

#release custody_release_shared :
  Surface.Statements.CustodyBound (25 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513

open ENNReal NNReal ROM in
/-- **Security of regular keys, shared budget.** The statement of `regular_release` with
`c = 59/16 + 2 / 2^160`: for a single regular key and every adversary that makes at most `q` hash
queries, including those that verify its output, and at most `qs ≤ 2^21` signing queries, the
EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`,
  `c = 59/16 + 2 / 2^160`.

The collisions of F, H and T, the digit-hash collision, the preimage of a derived sibling and the
accepted randomizers are charged to one query budget. The constant `c` is about 3.6875, so the
security level `160 − log₂ c` is about 158.12 bits. -/
theorem regular_release_shared :
    Surface.Statements.RegularBound (59 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 := by
  have hE : exhaustionBits = 1496310 := rfl
  have h := regularBoundShared
  rw [hE] at h
  exact h

#release regular_release_shared :
  Surface.Statements.RegularBound (59 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
      ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513

open ENNReal NNReal ROM in
/-- **Security of custody keys, shared budget with the query keyed by SK.prf.** The statement of
`custody_release` with `c = 17/8 + 2 / 2^160`: for a single custody key and every adversary that
makes at most `q` hash queries, including those that verify its output, and at most `qs ≤ 2^28`
signing queries, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`, `c = 17/8 + 2 / 2^160`.

The collisions of F, H and T, the digit-hash collision, the guessed randomizers and the query
keyed by SK.prf are charged to one query budget. The constant `c` is about 2.125, so the security
level `160 − log₂ c` is about 158.91 bits. -/
theorem custody_release_shared_prf :
    Surface.Statements.CustodyBound (17 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 := by
  have hE : exhaustionBits = 1496310 := rfl
  have h := custodyBoundPrf
  rw [hE] at h
  exact h

#release custody_release_shared_prf :
  Surface.Statements.CustodyBound (17 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513

open ENNReal NNReal ROM in
/-- **Security of regular keys, shared budget with the query keyed by SK.prf.** The statement of
`regular_release` with `c = 45/16 + 2 / 2^160`: for a single regular key and every adversary that
makes at most `q` hash queries, including those that verify its output, and at most `qs ≤ 2^21`
signing queries, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`,
  `c = 45/16 + 2 / 2^160`.

The collisions of F, H and T, the digit-hash collision, the preimage of a derived sibling, the
accepted randomizers and the query keyed by SK.prf are charged to one query budget. The constant
`c` is about 2.8125, so the security level `160 − log₂ c` is about 158.51 bits. -/
theorem regular_release_shared_prf :
    Surface.Statements.RegularBound (45 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 := by
  have hE : exhaustionBits = 1496310 := rfl
  have h := regularBoundPrf
  rw [hE] at h
  exact h

#release regular_release_shared_prf :
  Surface.Statements.RegularBound (45 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
      ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513

/-! ## Compositional finish (standard model, not release statements)

T6-B (`fv/plans/proof-compositional.md`): for every hash family `H : Hashes Id` and every
adversary, the EU-CMA advantage of the experiment of `Surface/Games.lean` with every hash query
answered by `H` is at most `Bonsai.T6B.bound`, a sum of advantages against the notions of
`Surface/Notions.lean` for explicit adversaries, plus the probability of an exhausted counter
search. No random oracle appears. The statement has the form `Surface.Statements.StandardModel`,
which is not a release statement: it is an inequality between advantages, not a security level.
`t6b_custody` and `t6b_regular` are T6-B for the two key modes; the bound and the table of its
adversaries are in `Bonsai/T6BMain.lean`.

Its parts for an arbitrary collection of tweakable hash functions are T2 for `d` instances of
WOTS-TW, T8 for WOTS+C, and L7 and L6. The targets of every adversary of the bound are bounded
by the counts of `Roadmap/Counts.lean`, and the queries of the PRF adversary for `K` and of the
ITSR adversary by `q_K` and `q_s` (the section on the counts of T6-B, at the end). -/

/-- **T6-B for custody keys.** -/
theorem t6b_custody :
    Surface.Statements.StandardModel .custody fun H A =>
      Bonsai.T6B.bound H .custody (ROM.T7B.toStandard A) :=
  ROM.T6B.standardModel .custody

/-- **T6-B for regular keys.** -/
theorem t6b_regular :
    Surface.Statements.StandardModel .regular fun H A =>
      Bonsai.T6B.bound H .regular (ROM.T7B.toStandard A) :=
  ROM.T6B.standardModel .regular

#print axioms t6b_custody
#print axioms t6b_regular
#print axioms Bonsai.T6B.advantage_le
#print axioms Roadmap.Wots.Scheme.advantage_le
#print axioms Roadmap.Wots.Counter.advantage_le
#print axioms Roadmap.L7.openPreAdvantage_le
#print axioms Roadmap.L6.preAdvantage_le
#print axioms Bonsai.Collection.wotsC_advantage_le
#print axioms ROM.T7B.experiment_eq_simulateQ
#print axioms Bonsai.T6B.Counts.length_targets_treeColl_run
#print axioms Bonsai.T6B.Counts.length_targets_rootsColl_run
#print axioms Bonsai.T6B.Counts.length_targets_otsKeyColl_run
#print axioms Bonsai.T6B.Counts.length_targets_leafColl_run
#print axioms Bonsai.T6B.Counts.length_targets_open_run
#print axioms ROM.T7B.experiment_eq_simulateQ

/-! ## B6-C: the compression model

The concrete B6 (`fv/plans/stretch-b6.md`): the four hash primitives composed from two ideal
compression functions (`Surface/Compression.lean`). The simulation bound `ROM.B6C.simulates`
says that the compression advantage is at most the advantage of the simulated adversary in the
idealized model plus `ROM.B6C.lossC`, so the release statements of the compression model hold at
the constants of `custody_release_shared_prf` and `regular_release_shared_prf`, with
`lossC q qs = C(N_S + 1, 2) / 2^256 + (q_b² + 2 q_b) / 2^512` added to `η`, where
`N_S = 2^48 + 2^40 + 2^32` and `q_b = q + 2^96 qs + 2^64`. -/

#print axioms ROM.B6C.prEvent_digitCollision_le
#print axioms ROM.B6C.simAdversary_queryBound
#print axioms ROM.B6C.prEvent_firstBlocks_collision_le
#print axioms ROM.B6C.simulates

open ENNReal NNReal ROM in
/-- **Security of custody keys in the compression model.** The statement of
`custody_release_shared_prf` for the compression experiment, with the loss of B6-C added to the
lower-order term: for a single custody key and every adversary of cost at most `q` compressions,
including those that verify its output, with at most `qs ≤ 2^28` signing queries on messages of
fewer than `2^64` bytes, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + q qs / 2^512 + (q + qs)² / 2^513`
  `  + C(N_S + 1, 2) / 2^256 + (q_b² + 2 q_b) / 2^512`,

with `c = 17/8 + 2 / 2^160`, `N_S = 2^48 + 2^40 + 2^32` and `q_b = q + 2^96 qs + 2^64`. -/
theorem custody_releaseC :
    Surface.Compression.CustodyBoundC (17 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 +
        (((2 ^ 48 + 2 ^ 40 + 2 ^ 32 + 1).choose 2 : ℕ) / 2 ^ 256 +
          ((q + qs * 2 ^ 96 + 2 ^ 64) ^ 2 + 2 * (q + qs * 2 ^ 96 + 2 ^ 64) : ℕ) / 2 ^ 512) := by
  have hE : exhaustionBits = 1496310 := rfl
  have h := B6C.custodyBoundC
  rw [hE] at h
  exact h

#release custody_releaseC :
  Surface.Compression.CustodyBoundC (17 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ 1496310 + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 +
      (((2 ^ 48 + 2 ^ 40 + 2 ^ 32 + 1).choose 2 : ℕ) / 2 ^ 256 +
        ((q + qs * 2 ^ 96 + 2 ^ 64) ^ 2 + 2 * (q + qs * 2 ^ 96 + 2 ^ 64) : ℕ) / 2 ^ 512)

open ENNReal NNReal ROM in
/-- **Security of regular keys in the compression model.** The statement of
`regular_release_shared_prf` for the compression experiment, with the loss of B6-C added to the
lower-order term: for a single regular key and every adversary of cost at most `q` compressions,
including those that verify its output, with at most `qs ≤ 2^21` signing queries on messages of
fewer than `2^64` bytes, the EU-CMA advantage is at most

  `c · q / 2^160 + 2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`
  `  + C(N_S + 1, 2) / 2^256 + (q_b² + 2 q_b) / 2^512`,

with `c = 45/16 + 2 / 2^160`, `N_S = 2^48 + 2^40 + 2^32` and `q_b = q + 2^96 qs + 2^64`. -/
theorem regular_releaseC :
    Surface.Compression.RegularBoundC (45 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 +
        (((2 ^ 48 + 2 ^ 40 + 2 ^ 32 + 1).choose 2 : ℕ) / 2 ^ 256 +
          ((q + qs * 2 ^ 96 + 2 ^ 64) ^ 2 + 2 * (q + qs * 2 ^ 96 + 2 ^ 64) : ℕ) / 2 ^ 512) := by
  have hE : exhaustionBits = 1496310 := rfl
  have h := B6C.regularBoundC
  rw [hE] at h
  exact h

#release regular_releaseC :
  Surface.Compression.RegularBoundC (45 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ 1496310 + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
      ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 +
      (((2 ^ 48 + 2 ^ 40 + 2 ^ 32 + 1).choose 2 : ℕ) / 2 ^ 256 +
        ((q + qs * 2 ^ 96 + 2 ^ 64) ^ 2 + 2 * (q + qs * 2 ^ 96 + 2 ^ 64) : ℕ) / 2 ^ 512)

/-! ## The counts of T6-B

The targets of the adversaries of `Bonsai.T6B.bound` against the notions with targets are at most
the counts of `Roadmap/Counts.lean`: SM-TCR (`q_4` to `q_7`) and T-openPRE (`q_8`) above, SM-PRE
with uniform targets (`q_sib`; none for a custody key, whose term A-PREU-H is 0), and through T8
and T2 the WOTS+C term: `q_G` instances and S-TCR(Prop) targets, `q_2` SM-UD and SM-PRE targets,
`q_3` SM-TCR targets (`Bonsai/T6BCountsWots.lean`, `Roadmap/WotsCounts.lean`). The PRF adversary
for `K` makes at most `q_K = 2` function queries, and for an adversary with at most `q_s` signing
queries the ITSR adversary makes at most `q_s` ITSR queries (`Bonsai/T6BQueries.lean`). The PRF
adversary for SK.seed asks its function oracle only at the public seed and one of at most `q_1`
secrets of the hypertree; the PRF adversary for SK.prf only at the inputs of at most `q_sib`
derived siblings (none for a custody key) and of randomizer candidates, of which there are at most
`q_s` for a custody key and `2^32 q_s` for a regular key (`Bonsai/T6BQueriesPrf.lean`). These
sections come after the release theorems so that the lines of the release log do not move. -/

#print axioms Bonsai.T6B.Counts.length_targets_sibling_run
#print axioms Bonsai.T6B.preUAdvantage_sibling_custody
#print axioms Bonsai.T6B.Counts.length_signed_wots_run
#print axioms Bonsai.T6B.Counts.length_targets_stcr_run
#print axioms Bonsai.T6B.Counts.length_signed_wotsTw_run
#print axioms Bonsai.T6B.Counts.length_targets_ud_run
#print axioms Bonsai.T6B.Counts.length_targets_tcr_run
#print axioms Bonsai.T6B.Counts.length_targets_pre_run
#print axioms Bonsai.T6B.isQueryBoundP_redK
#print axioms ROM.T6B.isQueryBoundP_redItsr
#print axioms Bonsai.T6B.Queries.allQueriesSatisfy_seedRun
#print axioms Bonsai.T6B.Queries.allQueriesSatisfy_redSeed
#print axioms Bonsai.T6B.Queries.card_secretSet_le
#print axioms Bonsai.T6B.Queries.allQueriesSatisfy_prfRun
#print axioms Bonsai.T6B.Queries.isQueryBoundP_prfRun
#print axioms Bonsai.T6B.Queries.allQueriesSatisfy_redPrf
#print axioms Bonsai.T6B.Queries.isQueryBoundP_redPrf
#print axioms ROM.T6B.isQueryBoundP_redPrf

/-! ## Roadmap report (advisory) -/

#roadmap_report

end Audit
