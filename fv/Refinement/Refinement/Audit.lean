import Extracted.Types
import Extracted.TypesExternal
import Extracted.FunsExternal
import Extracted.Funs
import Refinement.Bytes
import Refinement.Values
import Refinement.Statement
import Refinement.SignerStatement
import Refinement.Convert
import Refinement.Hash
import Refinement.Wots
import Refinement.Fors
import Refinement.Verify
import Refinement.Popcount
import Refinement.Search
import Refinement.SignWots
import Refinement.Tree
import Refinement.SignFors
import Refinement.SignedNode
import Refinement.SignBytes
import Refinement.Paths
import Refinement.Randomizer
import Refinement.SignLayers
import Refinement.Sign
import Refinement.Encode
import Refinement.KeyBuild
import Refinement.LeafChunks
import Refinement.KeyGen

/-!
# Audit

The release check of the package. Plan: `fv/plans/review-guide.md` (CI).

`#release` of `fv/Audit.lean` accepts only statements declared in `Surface.Statements`, and that
file imports the whole formalization, so this package has its own check in the same style.
`#refinement_release thm : Statement` fails the build unless all of the following hold:

- (a) `Statement` is a definition of the module `Refinement.Statement` or
  `Refinement.SignerStatement` whose type is `Prop`, with no universe parameters;
- (b) `thm` is a theorem with no universe parameters whose declared type is the constant
  `Statement` itself, so it has no hypotheses of its own;
- (c) every axiom that `thm` depends on is `propext`, `Classical.choice` or `Quot.sound`;
- (d) no module of the libraries `Extracted` and `Refinement` declares an `axiom`. This file
  imports every module of both libraries; a new module is added to the imports.

On success it logs one info line. On failure it reports every failed check in one error.
-/

namespace Refinement.Audit

open Lean Elab Command Meta

/-- The axioms that the release theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The modules that declare the release statements: the verifier's and the signer's. -/
def statementModules : List Name := [`Refinement.Statement, `Refinement.SignerStatement]

/-- The root names of the package's modules. -/
def packageRoots : List Name := [`Extracted, `Refinement]

/-- The module in which `c` is declared, if it is imported. -/
def moduleOf? (env : Environment) (c : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? c
  env.header.moduleNames[idx.toNat]?

/-- A comma-separated list of names. -/
def names (ns : Array Name) : String := ", ".intercalate (ns.toList.map toString)

/-- `#refinement_release thm : Statement` checks (a) to (d) of the module documentation. -/
syntax (name := refinementRelease) "#refinement_release " ident " : " ident : command

@[command_elab refinementRelease]
def elabRefinementRelease : CommandElab := fun stx => do
  let thmStx : Ident := ⟨stx[1]⟩
  let stmtStx : Ident := ⟨stx[3]⟩
  liftTermElabM do
    let thm ← realizeGlobalConstNoOverloadWithInfo thmStx
    let stmt ← realizeGlobalConstNoOverloadWithInfo stmtStx
    let env ← getEnv
    let some info := env.find? thm | throwError "unknown constant {thm}"
    let some sinfo := env.find? stmt | throwError "unknown constant {stmt}"
    let mut errors : Array MessageData := #[]
    -- (a) The statement.
    unless (moduleOf? env stmt).any (statementModules.contains ·) do
      errors := errors.push
        m!"(a) {.ofConstName stmt} is not declared in one of {names statementModules.toArray}"
    unless sinfo matches .defnInfo _ do
      errors := errors.push m!"(a) {.ofConstName stmt} is not a definition"
    unless sinfo.levelParams.isEmpty do
      errors := errors.push m!"(a) {.ofConstName stmt} has universe parameters {sinfo.levelParams}"
    unless sinfo.type.consumeMData == mkSort .zero do
      errors := errors.push m!"(a) the type of {.ofConstName stmt} is {sinfo.type}, not Prop"
    -- (b) The theorem.
    unless info matches .thmInfo _ do
      errors := errors.push m!"(b) {.ofConstName thm} is not a theorem"
    unless info.levelParams.isEmpty do
      errors := errors.push m!"(b) {.ofConstName thm} has universe parameters {info.levelParams}"
    unless info.type.consumeMData == mkConst stmt do
      errors := errors.push
        m!"(b) the type of {.ofConstName thm} is {info.type}, not the constant {.ofConstName stmt}"
    -- (c) The axioms of the theorem.
    let axioms ← collectAxioms thm
    let bad := axioms.filter (!allowedAxioms.contains ·)
    unless bad.isEmpty do
      errors := errors.push
        m!"(c) {.ofConstName thm} depends on axioms outside {names allowedAxioms.toArray}: {names bad}"
    -- (d) No axiom declared in the package.
    let inPackage (n : Name) : Bool := (moduleOf? env n).any (packageRoots.contains ·.getRoot)
    let declared := env.constants.fold (init := #[]) fun acc n ci =>
      if ci matches .axiomInfo _ && inPackage n then acc.push n else acc
    unless declared.isEmpty do
      errors := errors.push m!"(d) the package declares axioms: {names declared}"
    let modules := env.header.moduleNames.filter (packageRoots.contains ·.getRoot)
    unless errors.isEmpty do
      throwError (m!"release check failed for {.ofConstName thm}:" ++
        MessageData.joinSep (errors.toList.map (m!"\n- " ++ ·)) "")
    logInfo m!"release: {.ofConstName thm} : {.ofConstName stmt} — axioms: {names axioms}; \
      no axiom declared in the {modules.size} modules {names modules}"

end Refinement.Audit

#refinement_release Refinement.verify_refines : Refinement.VerifyRefines
#refinement_release Refinement.counter_refines : Refinement.CounterRefines
#refinement_release Refinement.digit_sum_refines : Refinement.DigitSumRefines
#refinement_release Refinement.signed_node_refines : Refinement.SignedNodeRefines
#refinement_release Refinement.sign_refines : Refinement.SignRefines
#refinement_release Refinement.sign_encodes : Refinement.SignEncodes
#refinement_release Refinement.key_build_refines : Refinement.KeyBuildRefines
#refinement_release Refinement.leaf_chunks_refine : Refinement.LeafChunksRefine
#refinement_release Refinement.key_gen_refines : Refinement.KeyGenRefines
#refinement_release Refinement.signer_refines : Refinement.SignerRefines
