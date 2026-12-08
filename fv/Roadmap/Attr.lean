import Lean

/-!
# Roadmap attribute and report

The attribute `@[roadmap "ID"]` and the advisory report of the dependency edges between tagged
constants.

Plan: `fv/plans/lean-components.md` (item 10); `fv/plans/review-guide.md` (CI, advisory report).

- `@[roadmap "ID"]` tags a constant with the identifier of a node or a hop of the plan, for
  example `"L3"`, `"CHAIN"`, `"ENC2"` or `"G3→G3.1"`. An identifier is a nonempty string without
  whitespace. Several constants may carry the same identifier; a constant carries at most one.
- `#roadmap_report` prints one line `U -> V` for every pair of identifiers such that a constant
  tagged `V` depends on a constant tagged `U`. Lines are deduplicated, sorted by byte order
  (as `LC_ALL=C sort`), and have the format of `fv/roadmap.edges`. Edges from an identifier to
  itself are omitted.
- `#roadmap_report nodes` prints one line `ID  constant` for every tagged constant, sorted by
  identifier and then by name.

A constant depends on the constants that occur in its type and in its value. The walk starts at
each tagged constant, passes through untagged constants and stops at tagged ones. It enters only
constants declared in the current file or in this project's modules (module roots `Surface`,
`Roadmap`, `Bonsai`, `ROM`, `Numerics`, `Pending`, `Audit`), not those of Lean, Mathlib or
VCVio. Results are memoized per constant, so each constant is visited once per report.

The report is advisory: the commands log an info message and never fail. They see only the
tagged constants of the modules that the current file imports.

This file imports only `Lean`, so that the standard-model modules can import it.
-/

namespace Roadmap.Attr

open Lean Elab Command

/-- The root components of the module names of this project. -/
def projectRoots : List Name :=
  [`Surface, `Roadmap, `Bonsai, `ROM, `Numerics, `Pending, `Audit]

/-- The tagged constants with their identifiers, from the imported modules and the current one. -/
initialize roadmapExt : SimplePersistentEnvExtension (Name × String) (NameMap String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, id) => m.insert n id
    addImportedFn := fun mods =>
      mods.foldl (init := {}) fun m entries =>
        entries.foldl (init := m) fun m (n, id) => m.insert n id
  }

/-- `@[roadmap "ID"]` tags a constant with the identifier `ID` of a node or hop of the plan. -/
syntax (name := roadmap) "roadmap " str : attr

initialize registerBuiltinAttribute {
  name := `roadmap
  descr := "tags a constant with the identifier of a roadmap node or hop"
  add := fun decl stx kind => do
    unless kind == AttributeKind.global do
      throwError "the attribute `roadmap` must be global"
    let some id := stx[1].isStrLit?
      | throwError "the attribute `roadmap` takes a string literal"
    if id.isEmpty || id.any Char.isWhitespace then
      throwError "invalid roadmap identifier {repr id}: it must be nonempty and contain no whitespace"
    if let some old := (roadmapExt.getState (← getEnv)).find? decl then
      throwError "{.ofConstName decl} is already tagged {repr old}"
    modifyEnv (roadmapExt.addEntry · (decl, id))
}

/-- The tagged constants with their identifiers. -/
def tagged (env : Environment) : NameMap String := roadmapExt.getState env

/-- Whether `n` is declared in a module of this project or in the current file. -/
def isProjectConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some mod => projectRoots.contains mod.getRoot
    | none => false

/-- The constants that occur in the type and in the value of `c`. -/
def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | none => #[]
  | some info =>
    let fromValue := match info.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => #[]
    info.type.getUsedConstants ++ fromValue

/-- The tagged constants that `c` depends on through untagged project constants. The state memoizes
the result per constant. A constant on a dependency cycle (possible only through unsafe
definitions) contributes nothing while it is being visited. -/
partial def taggedBelow (env : Environment) (tags : NameMap String) (c : Name) :
    StateM (NameMap NameSet) NameSet := do
  if let some s := (← get).find? c then
    return s
  modify (·.insert c {})
  let mut acc : NameSet := {}
  for d in usedConstants env c do
    if tags.contains d then
      acc := acc.insert d
    else if isProjectConst env d then
      acc := acc ∪ (← taggedBelow env tags d)
  modify (·.insert c acc)
  return acc

/-- The edges `U -> V` between identifiers, as sorted and deduplicated lines. -/
def edgeLines (env : Environment) : Array String := Id.run do
  let tags := tagged env
  let mut memo : NameMap NameSet := {}
  let mut lines : Std.HashSet String := {}
  for (c, idUser) in tags do
    let mut below : NameSet := {}
    for d in usedConstants env c do
      if tags.contains d then
        below := below.insert d
      else if isProjectConst env d then
        let (s, memo') := (taggedBelow env tags d).run memo
        memo := memo'
        below := below ∪ s
    for d in below do
      if let some idUsed := tags.find? d then
        if idUsed != idUser then
          lines := lines.insert s!"{idUsed} -> {idUser}"
  return lines.toArray.qsort (· < ·)

/-- The lines `ID  constant` for the tagged constants, sorted by identifier and then by name. -/
def nodeLines (env : Environment) : Array String :=
  let entries := (tagged env).toArray.qsort fun (a, i) (b, j) =>
    i < j || (i == j && a.toString < b.toString)
  entries.map fun (c, id) => s!"{id}  {c}"

/-- `#roadmap_report` logs the dependency edges `U -> V` between the identifiers of tagged
constants: the proof of a constant tagged `V` uses a constant tagged `U`. `#roadmap_report nodes`
logs the tagged constants with their identifiers instead. Both only log an info message. -/
syntax (name := roadmapReport) "#roadmap_report" (&" nodes")? : command

@[command_elab roadmapReport]
def elabRoadmapReport : CommandElab := fun stx => do
  let env ← getEnv
  let count := (tagged env).size
  if stx[1].isNone then
    let lines := edgeLines env
    let header := s!"roadmap: {lines.size} edges between the {count} tagged constants"
    logInfo (String.intercalate "\n" (header :: lines.toList))
  else
    let header := s!"roadmap: {count} tagged constants"
    logInfo (String.intercalate "\n" (header :: (nodeLines env).toList))

end Roadmap.Attr
