import ROM.Digit
import ROM.HiddenQueries
import Roadmap.Attr

/-!
# Pending register

The statements of the direct finish that are not proven, and the bound that follows from them.

Plan: `fv/plans/roadblocks.md` (mechanism); `fv/plans/proof-direct.md` (the assembly; statements
still to prove).

The register holds no `sorry` and no `axiom`. An open statement is a field of the structure
`ROM.OpenStatements`, a hypothesis of the theorem `ROM.bound_of_openStatements`, and nothing is
assumed. A field leaves the structure when its statement is a theorem. The release theorem
`custody_release : Surface.Statements.CustodyBound c c₀ η` exists once no field is left for
custody keys, and `#release` (`Audit.lean`) accepts no theorem with a hypothesis.

- `ROM.OpenStatements mode bChain bSecret bCover bSibling` has one field per open statement:
  - `hiddenChain` (RB-R2): `ROM.HiddenChainBound mode bChain`, a non-honest query at an honest
    chain step below the honest digit;
  - `unrevealed` (RB-R2): `ROM.UnrevealedQueryBound mode bSecret`, a non-honest query at the
    leaf call of an unrevealed FORS secret;
  - `coverage` (RB-B3): `ROM.CoverageBound mode bCover`, a win with a digest covered by the
    signing history;
  - `siblingPreimage` (RB-L3P), for a regular key only: the bound `bSibling` on a win by the
    preimage of a derived sibling.
- `ROM.openBound` is the bound of each kind of residual event: the proven bounds `q / 2^160`
  of the digit-hash collision (`ROM.prEvent_residualWin_digitCollision_le`) and `1 / 2^1496310`
  of the exhausted search (`ROM.prEvent_residualWin_searchExhausted_le`), and the open ones.
- `ROM.OpenStatements.pending` gives the hypothesis `ROM.Pending` of the assembly.
- `ROM.bound_of_openStatements`: `Statements.Bound mode 2 0 η` with
  `η q qs = 1 / 2^1496310 + bChain q qs + bSecret q qs + bCover q qs + bSibling q qs`. The
  constant 2 is one unit for the collision classes of F, H and T together and one for the
  digit-hash collision. The losses of the key hops are inside the open bounds.
-/

open ENNReal

namespace ROM

open Surface Surface.Spec Surface.Games Bonsai

/-- **The open statements of the direct finish**, for a key of mode `mode`, with their bounds as
parameters. -/
structure OpenStatements (mode : Mode) (bChain bSecret bCover bSibling : ℕ → ℕ → ℝ≥0∞) :
    Prop where
  /-- RB-R2: a non-honest query at an honest chain step below the honest digit. -/
  hiddenChain : HiddenChainBound mode bChain
  /-- RB-R2: a non-honest query at the leaf call of an unrevealed FORS secret. -/
  unrevealed : UnrevealedQueryBound mode bSecret
  /-- RB-B3: a win with a digest that the signing history covers. -/
  coverage : CoverageBound mode bCover
  /-- RB-L3P, regular keys only: a win by the preimage of a derived sibling. -/
  siblingPreimage : mode = .regular → ∀ (A : Adversary) (q qs : ℕ), SignerHyp mode qs →
    A.QueryBound q qs →
      Pr{let z ← directRun mode A}[ResidualWin .siblingPreimage z] ≤ bSibling q qs

/-- The bound of each kind of residual event: the proven bounds of the digit-hash collision and
of the exhausted search, and the bounds of the open statements. -/
noncomputable def openBound (bChain bSecret bCover bSibling : ℕ → ℕ → ℝ≥0∞) :
    ResidualKind → ℕ → ℕ → ℝ≥0∞
  | .siblingPreimage, q, qs => bSibling q qs
  | .searchExhausted, _, _ => 1 / 2 ^ exhaustionBits
  | .digitCollision, q, _ => q / 2 ^ 160
  | .hiddenChainValue, q, qs => bChain q qs
  | .secretsHonest, q, qs => bCover q qs + bSecret q qs

variable {mode : Mode} {bChain bSecret bCover bSibling : ℕ → ℕ → ℝ≥0∞}

/-- The open statements give the hypothesis of the assembly, with the proven bounds of the
digit-hash collision and of the exhausted search. -/
theorem OpenStatements.pending (h : OpenStatements mode bChain bSecret bCover bSibling) :
    Pending mode (openBound bChain bSecret bCover bSibling) where
  residual kind hk A q qs hs hA := by
    cases kind with
    | siblingPreimage =>
      cases mode with
      | custody => exact absurd rfl (hk rfl)
      | regular => exact h.siblingPreimage rfl A q qs hs hA
    | searchExhausted => exact prEvent_residualWin_searchExhausted_le mode A
    | digitCollision => exact prEvent_residualWin_digitCollision_le hA
    | hiddenChainValue => exact residual_hiddenChainValue_le h.hiddenChain A q qs hs hA
    | secretsHonest =>
      exact residual_secretsHonest_le h.coverage (unrevealedBound_of_queryBound h.unrevealed)
        A q qs hs hA

/-- **The bound of the direct finish, from the open statements.** A key of mode `mode` satisfies
the EU-CMA bound with `c = 2`, `c₀ = 0` and the lower-order term
`1 / 2^1496310 + bChain + bSecret + bCover + bSibling`. -/
@[roadmap "DIRECT"]
theorem bound_of_openStatements (h : OpenStatements mode bChain bSecret bCover bSibling) :
    Statements.Bound mode 2 0 fun q qs =>
      1 / 2 ^ exhaustionBits + bChain q qs + bSecret q qs + bCover q qs + bSibling q qs := by
  intro A q qs hs hA
  refine (advantage_le_of_pending h.pending A q qs hs hA).trans (le_of_eq ?_)
  have hsum : ∑ kind, openBound bChain bSecret bCover bSibling kind q qs =
      bSibling q qs + (1 / 2 ^ exhaustionBits + (q / 2 ^ 160 + (bChain q qs +
        (bCover q qs + bSecret q qs)))) := by
    simp [Finset.univ, Fintype.elems, openBound]
  rw [hsum, add_zero, two_mul, ENNReal.add_div]
  ring

end ROM
