import ROM.Direct
import Bonsai.Revealed

/-!
# The residual event `secretsHonest` on the run: coverage or an unrevealed secret

The residual event "every FORS secret of the forgery is honest" of the direct finish splits, on
every run, into two events: the digest of the forgery is covered by the signing history (FORS
coverage, B3), or the forgery contains an honest FORS secret that no signing answer reveals (a
hidden input, R2).

Plan: `fv/plans/proof-direct.md` (the game sequence, hops G2 → G3 and G4; the assembly;
the hidden-input events); `fv/plans/proof-coverage.md`; `fv/plans/roadblocks.md` (RB-B3,
RB-R2).

- `runDigests z` are the digests of the answered signing queries of the run `z`, under the table
  of its final cache.
- `CoveredWin z`: the adversary wins, every FORS secret of its signature is honest, and the
  digest of its output is covered by the signing history in the sense of
  `Numerics.Num2.Covered`.
- `UnrevealedWin z`: the adversary wins, and some FORS secret of its signature is the honest
  secret at a leaf that the signing history does not reveal.
- `coveredWin_or_unrevealedWin`: the residual event `secretsHonest` gives one of the two.
- `CoverageBound mode b` and `UnrevealedBound mode b` are the bounds on the two events, as
  propositions. The first is proven for custody keys (`ROM.coverageBound_custody`) and open for
  regular keys. The assembly bounds `UnrevealedWin` together with the hidden chain values, in both
  key modes (`ROM.prEvent_hiddenWin_le`).
- `residual_secretsHonest_le` bounds the residual event `secretsHonest` by the sum of the two
  bounds.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai Numerics.Num2

/-- The signing queries of a transcript with their answers, as a list of pairs. -/
def Transcript.signedList (t : Transcript) : List (Bytes × Option Bytes) :=
  t.signed.map fun e => (e.1, e.2)

/-- The digests of the answered signing queries of the run `z`, under the table of its final
cache and the public key of the transcript. -/
def runDigests (z : Transcript × OwnedCache Owner hashSpec) : List (Vector UInt8 64) :=
  signedDigests (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.publicKey z.1.signedList

/-- **The adversary wins with a covered digest.** The adversary wins the run `z`, its signature
decodes to `σ`, every FORS secret of `σ` is the honest secret at the leaf that the digest of its
output selects, and that digest is covered by the signing history: in each of the eighteen FORS
trees, some answered signing query has the same position and the same index
(`Numerics.Num2.Covered`). The digests are taken under the table of the final cache. This is the
event of FORS coverage (B3). -/
def CoveredWin (z : Transcript × OwnedCache Owner hashSpec) : Prop :=
  z.1.wins = true ∧ ∃ σ : Signature, Signature.decode z.1.sig = some σ ∧
    ResidualEvent (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds
      (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        z.1.M).run)
      (forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        z.1.M).run) σ .secretsHonest ∧
    Covered ((runDigests z).map digestSig)
      (digestSig (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        z.1.M).run)

/-- **The adversary wins with an unrevealed honest FORS secret.** The adversary wins the run
`z`, its signature decodes to `σ`, and some FORS secret of `σ` is the honest secret at the leaf
that the digest of its output selects, a leaf that no answered signing query reveals
(`Bonsai.Revealed`). This is a preimage with a hidden honest input (R2). -/
def UnrevealedWin (z : Transcript × OwnedCache Owner hashSpec) : Prop :=
  z.1.wins = true ∧ ∃ σ : Signature, Signature.decode z.1.sig = some σ ∧
    UnrevealedSecret (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds (runDigests z)
      (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        z.1.M).run)
      (forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        z.1.M).run) σ

/-- **The residual event `secretsHonest` is coverage or an unrevealed secret.** -/
theorem coveredWin_or_unrevealedWin {z : Transcript × OwnedCache Owner hashSpec}
    (h : ResidualWin .secretsHonest z) : CoveredWin z ∨ UnrevealedWin z := by
  obtain ⟨hwin, σ, hσ, hres⟩ := h
  rcases secretsHonest_revealed_or_unrevealed (runDigests z) hres with hall | hun
  · exact .inl ⟨hwin, σ, hσ, hres, (covered_iff_revealed _ _).mpr hall⟩
  · exact .inr ⟨hwin, σ, hσ, hun⟩

/-- **The statement of FORS coverage** (RB-B3; proven for custody keys, `ROM.coverageBound_custody`,
and open for regular keys), for a key of mode `mode` and a bound `b q qs`: for every adversary of
cost at most `q` with at most `qs` signing queries within the budget of the mode, the probability
that it wins the run of the direct finish with a covered digest is at most `b q qs`. -/
def CoverageBound (mode : Mode) (b : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Adversary) (q qs : ℕ), SignerHyp mode qs → A.QueryBound q qs →
    Pr{let z ← directRun mode A}[CoveredWin z] ≤ b q qs

/-- **The statement on wins with an unrevealed FORS secret** (RB-R2), for a key of mode `mode` and a
bound `b q qs`: for every adversary of cost at most `q` with at most `qs` signing queries within the
budget of the mode, the probability that it wins the run of the direct finish with an unrevealed
honest FORS secret is at most `b q qs`. -/
def UnrevealedBound (mode : Mode) (b : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Adversary) (q qs : ℕ), SignerHyp mode qs → A.QueryBound q qs →
    Pr{let z ← directRun mode A}[UnrevealedWin z] ≤ b q qs

/-- **The bound of the residual event `secretsHonest`, from its two parts.**
The probability that the adversary wins with every FORS secret honest is at most the bound of
FORS coverage plus the bound on unrevealed FORS secrets. -/
theorem residual_secretsHonest_le {mode : Mode} {bc bu : ℕ → ℕ → ℝ≥0∞}
    (hc : CoverageBound mode bc) (hu : UnrevealedBound mode bu) (A : Adversary) (q qs : ℕ)
    (hs : SignerHyp mode qs) (hA : A.QueryBound q qs) :
    Pr{let z ← directRun mode A}[ResidualWin .secretsHonest z] ≤ bc q qs + bu q qs :=
  calc Pr{let z ← directRun mode A}[ResidualWin .secretsHonest z]
      ≤ Pr{let z ← directRun mode A}[CoveredWin z ∨ UnrevealedWin z] :=
        prEvent_mono _ _ _ fun _ h => coveredWin_or_unrevealedWin h
    _ ≤ Pr{let z ← directRun mode A}[CoveredWin z] +
          Pr{let z ← directRun mode A}[UnrevealedWin z] := prEvent_or_le _ _ _
    _ ≤ bc q qs + bu q qs := add_le_add (hc A q qs hs hA) (hu A q qs hs hA)

end ROM
