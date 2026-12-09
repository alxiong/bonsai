import ROM.CoverageBound
import ROM.Digit
import ROM.HiddenQueries
import ROM.Sibling
import Numerics.Num3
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

- `ROM.OpenStatements mode bChain bSecret bCover` has one field per open statement:
  - `hiddenChain` (RB-R2): `ROM.HiddenChainBound mode bChain`, a non-honest query at an honest
    chain step below the honest digit;
  - `unrevealed` (RB-R2): `ROM.UnrevealedQueryBound mode bSecret`, a non-honest query at the
    leaf call of an unrevealed FORS secret;
  - `coverage` (RB-B3): `ROM.CoverageBound mode bCover`, a win with a digest covered by the
    signing history (proven for custody keys, `ROM.coverageBound_custody`).
- `ROM.siblingBound mode q` is the bound of the preimage of a derived sibling: 0 for a custody
  key, which has no derived sibling, and `q / 2^160` for a regular key
  (`ROM.prEvent_residualWin_siblingPreimage_le`).
- `ROM.openBound mode` is the bound of each kind of residual event: the proven bounds `q / 2^160`
  of the digit-hash collision (`ROM.prEvent_residualWin_digitCollision_le`), `1 / 2^1496310`
  of the exhausted search (`ROM.prEvent_residualWin_searchExhausted_le`) and `ROM.siblingBound`,
  and the open ones.
- `ROM.OpenStatements.pending` gives the hypothesis `ROM.Pending` of the assembly.
- `ROM.bound_of_openStatements`: `Statements.Bound mode 2 0 η` with
  `η q qs = 1 / 2^1496310 + bChain q qs + bSecret q qs + bCover q qs + siblingBound mode q`. The
  constant 2 is one unit for the collision classes of F, H and T together and one for the
  digit-hash collision. The losses of the key hops are inside the open bounds.

For a custody key two statements are open, `ROM.HiddenChainBound` and `ROM.UnrevealedQueryBound`:

- `ROM.custody_bound_of_hidden`: `Statements.Bound .custody 2 0 η` from these two, with FORS
  coverage proven and no sibling term.
- `ROM.custodyBound_of_hidden` (NUM3): the form of the release statement. If
  `bChain + bSecret ≤ cH · q / 2^160 + kH · q / 2^320 + ηH` and `ηH ≤ 2^-161` within the
  resources, then `Statements.CustodyBound c 0 η` with `c = 33/8 + cH + (1 + kH) / 2^160` and
  `η q qs = 1 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513 + ηH q qs`.
- `ROM.custodyBound_of_hidden_of_eq`: the same with `c` and `η` as the release theorem writes
  them. `custody_release` is an application of it.
-/

open ENNReal NNReal

namespace ROM

open Surface Surface.Spec Surface.Games Bonsai

/-- **The open statements of the direct finish**, for a key of mode `mode`, with their bounds as
parameters. -/
structure OpenStatements (mode : Mode) (bChain bSecret bCover : ℕ → ℕ → ℝ≥0∞) : Prop where
  /-- RB-R2: a non-honest query at an honest chain step below the honest digit. -/
  hiddenChain : HiddenChainBound mode bChain
  /-- RB-R2: a non-honest query at the leaf call of an unrevealed FORS secret. -/
  unrevealed : UnrevealedQueryBound mode bSecret
  /-- RB-B3: a win with a digest that the signing history covers. -/
  coverage : CoverageBound mode bCover

/-- The bound of a win by the preimage of a derived sibling: 0 for a custody key, which has no
derived sibling, and `q / 2^160` for a regular key. -/
noncomputable def siblingBound : Mode → ℕ → ℝ≥0∞
  | .custody, _ => 0
  | .regular, q => q / 2 ^ 160

/-- The bound of each kind of residual event for a key of mode `mode`: the proven bounds of the
digit-hash collision, of the exhausted search and of the preimage of a derived sibling, and the
bounds of the open statements. -/
noncomputable def openBound (mode : Mode) (bChain bSecret bCover : ℕ → ℕ → ℝ≥0∞) :
    ResidualKind → ℕ → ℕ → ℝ≥0∞
  | .siblingPreimage, q, _ => siblingBound mode q
  | .searchExhausted, _, _ => 1 / 2 ^ exhaustionBits
  | .digitCollision, q, _ => q / 2 ^ 160
  | .hiddenChainValue, q, qs => bChain q qs
  | .secretsHonest, q, qs => bCover q qs + bSecret q qs

variable {mode : Mode} {bChain bSecret bCover : ℕ → ℕ → ℝ≥0∞}

/-- The open statements give the hypothesis of the assembly, with the proven bounds of the
digit-hash collision, of the exhausted search and of the preimage of a derived sibling. -/
theorem OpenStatements.pending (h : OpenStatements mode bChain bSecret bCover) :
    Pending mode (openBound mode bChain bSecret bCover) where
  residual kind hk A q qs hs hA := by
    cases kind with
    | siblingPreimage =>
      cases mode with
      | custody => exact absurd rfl (hk rfl)
      | regular => exact prEvent_residualWin_siblingPreimage_le hA
    | searchExhausted => exact prEvent_residualWin_searchExhausted_le mode A
    | digitCollision => exact prEvent_residualWin_digitCollision_le hA
    | hiddenChainValue => exact residual_hiddenChainValue_le h.hiddenChain A q qs hs hA
    | secretsHonest =>
      exact residual_secretsHonest_le h.coverage (unrevealedBound_of_queryBound h.unrevealed)
        A q qs hs hA

/-- **The bound of the direct finish, from the open statements.** A key of mode `mode` satisfies
the EU-CMA bound with `c = 2`, `c₀ = 0` and the lower-order term
`1 / 2^1496310 + bChain + bSecret + bCover + siblingBound mode`. -/
@[roadmap "DIRECT"]
theorem bound_of_openStatements (h : OpenStatements mode bChain bSecret bCover) :
    Statements.Bound mode 2 0 fun q qs =>
      1 / 2 ^ exhaustionBits + bChain q qs + bSecret q qs + bCover q qs + siblingBound mode q := by
  intro A q qs hs hA
  refine (advantage_le_of_pending h.pending A q qs hs hA).trans (le_of_eq ?_)
  have hsum : ∑ kind, openBound mode bChain bSecret bCover kind q qs =
      siblingBound mode q + (1 / 2 ^ exhaustionBits + (q / 2 ^ 160 + (bChain q qs +
        (bCover q qs + bSecret q qs)))) := by
    simp [Finset.univ, Fintype.elems, openBound]
  rw [hsum, add_zero, two_mul, ENNReal.add_div]
  ring

/-! ## Custody keys -/

/-- **The custody bound, from the two open statements on hidden inputs.** FORS coverage enters
with its proven bound (`ROM.coverageBound_custody`), and a custody key has no derived sibling. -/
theorem custody_bound_of_hidden (hc : HiddenChainBound .custody bChain)
    (hu : UnrevealedQueryBound .custody bSecret) :
    Statements.Bound .custody 2 0 fun q qs =>
      1 / 2 ^ exhaustionBits + bChain q qs + bSecret q qs + Coverage.custodyCoverBound q qs := by
  have h : OpenStatements .custody bChain bSecret Coverage.custodyCoverBound :=
    ⟨hc, hu, coverageBound_custody⟩
  simpa only [siblingBound, add_zero] using bound_of_openStatements h

/-- The exponent of the exhaustion term is at least 200. -/
theorem le_exhaustionBits : 200 ≤ exhaustionBits :=
  Nat.le_sub_of_add_le (by norm_num [Numerics.Num3.otsExhaustionBits])

/-- **NUM3, custody keys, direct finish.** Let the bounds of the two open statements on hidden
inputs sum to at most `cH · q / 2^160 + kH · q / 2^320 + ηH q qs`, with `ηH q qs ≤ 2^-161` for
`q ≤ 2^160` and `qs ≤ 2^28`. Then the custody statement holds with
`c = 33/8 + cH + (1 + kH) / 2^160`, `c₀ = 0` and the lower-order term
`1 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513 + ηH q qs`.

In `c`, `33/8` is 1 for the collisions of F, H and T, 1 for the digit-hash collision and `17/8`
for FORS coverage, and each term `q / 2^320` counts `2^-160`. -/
@[roadmap "NUM3"]
theorem custodyBound_of_hidden {cH kH : ℝ≥0} {ηH : ℕ → ℕ → ℝ≥0∞}
    (hc : HiddenChainBound .custody bChain) (hu : UnrevealedQueryBound .custody bSecret)
    (hlin : ∀ q qs : ℕ, bChain q qs + bSecret q qs ≤
      cH * q / 2 ^ 160 + kH * q / 2 ^ 320 + ηH q qs)
    (hηH : ∀ q qs : ℕ, q ≤ 2 ^ 160 → qs ≤ 2 ^ 28 → ηH q qs ≤ 1 / 2 ^ 161) :
    Statements.CustodyBound (33 / 8 + cH + (1 + kH) / 2 ^ 160) 0 fun q qs =>
      1 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 +
        ηH q qs := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs =>
    Numerics.Num3.custody_lowerOrder_le hq hs.budget le_exhaustionBits (hηH q qs hq hs.budget)⟩
  refine (custody_bound_of_hidden hc hu A q qs hs hA).trans ?_
  beta_reduce
  rw [ENNReal.coe_zero, add_zero, ← Numerics.Num3.custody_linear_eq,
    Coverage.custodyCoverBound_eq, add_assoc (1 / 2 ^ exhaustionBits) (bChain q qs)]
  refine (add_le_add le_rfl (add_le_add (add_le_add le_rfl (hlin q qs)) le_rfl)).trans
    (le_of_eq ?_)
  ring

/-- **`ROM.custodyBound_of_hidden` with `c` and `η` as the release theorem writes them.** The
constant `c` may be any value that is at least `33/8 + cH + (1 + kH) / 2^160`. For `ηH = 0`, the
hypothesis `hη` is `fun _ _ => (add_zero _).symm`. -/
theorem custodyBound_of_hidden_of_eq {cH kH c : ℝ≥0} {ηH η : ℕ → ℕ → ℝ≥0∞}
    (hc : HiddenChainBound .custody bChain) (hu : UnrevealedQueryBound .custody bSecret)
    (hlin : ∀ q qs : ℕ, bChain q qs + bSecret q qs ≤
      cH * q / 2 ^ 160 + kH * q / 2 ^ 320 + ηH q qs)
    (hηH : ∀ q qs : ℕ, q ≤ 2 ^ 160 → qs ≤ 2 ^ 28 → ηH q qs ≤ 1 / 2 ^ 161)
    (hle : 33 / 8 + cH + (1 + kH) / 2 ^ 160 ≤ c)
    (hη : ∀ q qs : ℕ, η q qs = 1 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 +
      ((q + qs) ^ 2 : ℕ) / 2 ^ 513 + ηH q qs) :
    Statements.CustodyBound c 0 η := by
  obtain rfl : η = _ := funext₂ hη
  have h := custodyBound_of_hidden hc hu hlin hηH
  exact ⟨fun A q qs hs hA => (h.1 A q qs hs hA).trans (add_le_add (ENNReal.div_le_div_right
    (mul_le_mul_left (ENNReal.coe_le_coe.2 hle) _) _) le_rfl), h.2⟩

end ROM
