import ROM.CoverageLemma
import Bonsai.Revealed

/-!
# The ideal coverage under a uniform law is the average of NUM2

The coverage of the ideal experiment of `ROM/CoverageLemma.lean` (`ROM.avgCov`), for a law that
gives every signature the same probability, is the expected covered fraction of
`Numerics/Num2.lean` (`Numerics.Num2.avgCoveredFraction`) with every position live.

Plan: `fv/plans/proof-coverage.md` (NUM2 to B3).

The declarations of this file are in the namespace `ROM.Coverage`.

- `expDraw_uniform`: the expectation under a uniform law on a finite type is the sum over the
  type divided by its cardinality.
- `covProb_uniform`: under a uniform law, `ROM.covProb draw covered r h a` is the number of
  tuples of `r` tags whose extension of the history `h` covers `a`, over the number of tuples.
- `avgCov_uniform`: under a uniform law, `ROM.avgCov draw covered n []` is the number of pairs of
  a tuple of `n` tags and a tag covered by the tuple, over the number of pairs.
- `avgCov_eq_of_uniform`, `avgCov_le_of_uniform`: for a uniform law on the signatures of NUM2,
  `ROM.avgCov draw Covered n []` is `avgCoveredFraction` with every position live, and a rational
  bound on the latter is a bound on the former.
- `digestDraw` is the law of the position and FORS indices of a uniform 64-byte digest, and
  `avgCov_digestDraw_le` is the bound `2^-163` of NUM2 for custody keys in the form of
  `ROM.avgCov`, given that this law is uniform.
-/

open OracleComp ENNReal Numerics.Num2

namespace ROM.Coverage

/-! ## A uniform law on a finite type -/

section Uniform

variable {S : Type} [Fintype S]

/-- The expectation under a law that gives every element of a finite type the same probability is
the sum over the type divided by its cardinality. -/
theorem expDraw_uniform (draw : ProbComp S)
    (hdraw : ∀ a, Pr{let b ← draw}[b = a] = 1 / (Fintype.card S : ℝ≥0∞)) (φ : S → ℝ≥0∞) :
    expDraw draw φ = (∑ a, φ a) / (Fintype.card S : ℝ≥0∞) := by
  rw [expDraw, tsum_fintype]
  simp_rw [hdraw]
  rw [← Finset.mul_sum, one_div, ENNReal.div_eq_inv_mul]

/-- The tuples of `r + 1` elements whose extension of the list `h` satisfies `P`, counted by
their last element. -/
theorem card_filter_ofFn_succ (P : List S → Prop) [DecidablePred P] (r : ℕ) (h : List S) :
    (Finset.univ.filter fun ω : Fin (r + 1) → S => P (List.ofFn ω ++ h)).card =
      ∑ b, (Finset.univ.filter fun ω : Fin r → S => P (List.ofFn ω ++ b :: h)).card := by
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type
    (f := fun p : S × (Fin r → S) => if P (List.ofFn p.2 ++ p.1 :: h) then 1 else 0)]
  refine (Fintype.sum_equiv (Fin.snocEquiv fun _ => S) _ _ fun p => ?_).symm
  have key : List.ofFn (Fin.snocEquiv (fun _ => S) p) ++ h = List.ofFn p.2 ++ p.1 :: h := by
    rw [List.ofFn_succ']
    simp [Fin.snocEquiv]
  simp only [key]

variable (covered : List S → S → Prop) [∀ h, DecidablePred (covered h)]

/-- Under a uniform law, the probability that the history `h` extended by `r` draws covers the
tag `a` is the number of tuples of `r` tags whose extension of `h` covers `a`, over the number of
tuples. -/
theorem covProb_uniform (draw : ProbComp S)
    (hdraw : ∀ a, Pr{let b ← draw}[b = a] = 1 / (Fintype.card S : ℝ≥0∞)) (r : ℕ) (h : List S)
    (a : S) :
    covProb draw covered r h a =
      ((Finset.univ.filter fun ω : Fin r → S => covered (List.ofFn ω ++ h) a).card : ℝ≥0∞) /
        (Fintype.card S : ℝ≥0∞) ^ r := by
  induction r generalizing h with
  | zero =>
    rw [covProb_zero]
    by_cases hc : covered h a <;> simp [hc]
  | succ r ih =>
    rw [covProb_succ, expDraw_uniform draw hdraw]
    simp_rw [ih]
    rw [card_filter_ofFn_succ (fun l => covered l a), Nat.cast_sum]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_assoc, pow_succ,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (by finiteness))]

/-- Under a uniform law, the coverage of the ideal experiment with `n` draws is the number of
pairs of a tuple of `n` tags and a tag covered by the tuple, over the number of pairs. -/
theorem avgCov_uniform (draw : ProbComp S)
    (hdraw : ∀ a, Pr{let b ← draw}[b = a] = 1 / (Fintype.card S : ℝ≥0∞)) (n : ℕ) :
    avgCov draw covered n [] =
      ((∑ ω : Fin n → S, (Finset.univ.filter fun a => covered (List.ofFn ω) a).card : ℕ) : ℝ≥0∞) /
        ((Fintype.card S ^ n * Fintype.card S : ℕ) : ℝ≥0∞) := by
  have hcomm : ∑ a, (Finset.univ.filter fun ω : Fin n → S => covered (List.ofFn ω) a).card =
      ∑ ω : Fin n → S, (Finset.univ.filter fun a => covered (List.ofFn ω) a).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [avgCov, expDraw_uniform draw hdraw]
  simp_rw [covProb_uniform covered draw hdraw, List.append_nil]
  rw [← hcomm, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_assoc,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (by finiteness))]

end Uniform

/-! ## The signatures of NUM2 -/

section Num2

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {k m : ℕ}

/-- The average of NUM2 with every position live is the number of pairs of a tuple of `n`
signatures and a signature covered by the tuple, over the number of pairs. -/
theorem avgCoveredFraction_refl (n : ℕ) :
    avgCoveredFraction (Function.Embedding.refl Pos) k m n =
      ((∑ ω : Fin n → Sig Pos k m,
          (Finset.univ.filter fun a => Covered (List.ofFn ω) a).card : ℕ) : ℚ) /
        ((Fintype.card (Sig Pos k m) ^ n * Fintype.card (Sig Pos k m) : ℕ) : ℚ) := by
  have hH : ∀ ω : Fin n → Sig Pos k m,
      toHistory (Function.Embedding.refl Pos) ω = List.ofFn ω := fun _ => rfl
  rw [avgCoveredFraction]
  simp_rw [hH, coveredFraction]
  rw [← Finset.sum_div, div_div, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [mul_comm]

/-- A bound by a ratio of natural numbers on a ratio of natural numbers with a positive
denominator, moved from the rationals to the extended nonnegative reals. -/
theorem natCast_div_le_of_rat {A B N D : ℕ} (hB : 0 < B) (hD : 0 < D)
    (h : (A : ℚ) / B ≤ (N : ℚ) / D) : (A : ℝ≥0∞) / B ≤ (N : ℝ≥0∞) / D := by
  have hnat : A * D ≤ N * B := by
    rw [div_le_div_iff₀ (by exact_mod_cast hB) (by exact_mod_cast hD)] at h
    exact_mod_cast h
  rw [ENNReal.div_le_iff (by exact_mod_cast hB.ne') (ENNReal.natCast_ne_top _), mul_comm,
    ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hD.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_comm N B] at hnat
  exact_mod_cast hnat

/-- For a law that gives every signature the same probability, the coverage of the ideal experiment
of `ROM.avgCov` with `n` draws is the average of NUM2 with every position live. -/
theorem avgCov_le_of_uniform (draw : ProbComp (Sig Pos k m))
    (hdraw : ∀ a, Pr{let b ← draw}[b = a] = 1 / (Fintype.card (Sig Pos k m) : ℝ≥0∞))
    (n : ℕ) {N D : ℕ} (hD : 0 < D)
    (hle : avgCoveredFraction (Function.Embedding.refl Pos) k m n ≤ (N : ℚ) / D) :
    avgCov draw Covered n [] ≤ (N : ℝ≥0∞) / D := by
  rcases Nat.eq_zero_or_pos (Fintype.card (Sig Pos k m)) with h0 | hpos
  · have : IsEmpty (Sig Pos k m) := Fintype.card_eq_zero_iff.mp h0
    rw [avgCov, expDraw, tsum_empty]
    exact zero_le
  · rw [avgCov_uniform Covered draw hdraw]
    rw [avgCoveredFraction_refl] at hle
    exact natCast_div_le_of_rat (Nat.mul_pos (Nat.pow_pos hpos) hpos) hD hle

/-- For a law that gives every signature the same probability, the coverage of the ideal experiment
of `ROM.avgCov` with `n` draws equals the average of NUM2 with every position live. -/
theorem avgCov_eq_of_uniform (draw : ProbComp (Sig Pos k m))
    (hdraw : ∀ a, Pr{let b ← draw}[b = a] = 1 / (Fintype.card (Sig Pos k m) : ℝ≥0∞)) (n : ℕ) :
    avgCov draw Covered n [] =
      ENNReal.ofReal ((avgCoveredFraction (Function.Embedding.refl Pos) k m n : ℚ) : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card (Sig Pos k m)) with h0 | hpos
  · have : IsEmpty (Sig Pos k m) := Fintype.card_eq_zero_iff.mp h0
    rw [avgCov, expDraw, tsum_empty, avgCoveredFraction_refl, h0]
    simp
  · have hB : 0 < Fintype.card (Sig Pos k m) ^ n * Fintype.card (Sig Pos k m) :=
      Nat.mul_pos (Nat.pow_pos hpos) hpos
    rw [avgCov_uniform Covered draw hdraw, avgCoveredFraction_refl, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast, ENNReal.ofReal_div_of_pos (by exact_mod_cast hB), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]

end Num2

/-! ## The digests of Bonsai -/

/-- The law of the position and FORS indices of a uniform 64-byte digest. -/
noncomputable def digestDraw : ProbComp (Sig (Fin (2 ^ 32)) 18 (2 ^ Surface.Spec.forsHeight)) :=
  Bonsai.digestSig <$> ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))

/-- There are `2^212` pairs of a position among `2^32` and eighteen FORS indices below `2^10`. -/
theorem card_sig_digest :
    Fintype.card (Sig (Fin (2 ^ 32)) 18 (2 ^ Surface.Spec.forsHeight)) = 2 ^ 212 := by
  rw [card_sig, Fintype.card_fin]
  norm_num [Surface.Spec.forsHeight]

/-- NUM2 in the form of `ROM.avgCov`, custody keys: given that the position and indices of a uniform
digest are uniform, the ideal coverage with `n ≤ 2^28` signatures is at most `2^-163`. -/
theorem avgCov_digestDraw_le
    (hunif : ∀ a : Sig (Fin (2 ^ 32)) 18 (2 ^ Surface.Spec.forsHeight),
      Pr{let D ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[Bonsai.digestSig D = a] =
        1 / 2 ^ 212)
    {n : ℕ} (hn : n ≤ 2 ^ 28) :
    avgCov digestDraw Covered n [] ≤ 1 / 2 ^ 163 := by
  have hcard : (Fintype.card (Sig (Fin (2 ^ 32)) 18 (2 ^ Surface.Spec.forsHeight)) : ℝ≥0∞) =
      2 ^ 212 := by
    rw [card_sig_digest, Nat.cast_pow, Nat.cast_ofNat]
  have hdraw : ∀ a, Pr{let b ← digestDraw}[b = a] =
      1 / (Fintype.card (Sig (Fin (2 ^ 32)) 18 (2 ^ Surface.Spec.forsHeight)) : ℝ≥0∞) := by
    intro a
    rw [hcard, ← hunif a, digestDraw, prEvent_map]
  have hnum : avgCoveredFraction (Function.Embedding.refl (Fin (2 ^ 32))) 18
      (2 ^ Surface.Spec.forsHeight) n ≤ ((1 : ℕ) : ℚ) / ((2 ^ 163 : ℕ) : ℚ) := by
    rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    exact avgCoveredFraction_custody_le_sharp _ (Fintype.card_fin _) (Fintype.card_fin _) hn
  have h := avgCov_le_of_uniform digestDraw hdraw n (Nat.pow_pos (by norm_num)) hnum
  rwa [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h

end ROM.Coverage
