import ROM.Digit
import Bonsai.SiblingCalls

/-!
# The preimage of a derived sibling (L3P)

The class "an H output equal to a derived sibling" of hop G3 → G3.1, bounded in the random-oracle
model: the authentication path of the forgery passes the position of a derived sibling, and H of
the forged children at the address of that position is the value of the sibling.

Plan: `fv/plans/proof-direct.md` (the game sequence; statements still to prove: preimage of a
derived sibling); `fv/plans/lemmas.md` (L3P); `fv/plans/roadblocks.md` (RB-L3P).

**Headline** (`prEvent_residualWin_siblingPreimage_le`). For an adversary of cost at most `q`, in
the run of the direct finish (`ROM.directRun`), the probability that the adversary wins by the
residual event `Bonsai.ResidualKind.siblingPreimage` is at most `q / 2^160`. It is stated for both
key modes; for a custody key the event is empty. `siblingPreimage_regular` is the instance for
regular keys in the form of the field `siblingPreimage` of `ROM.OpenStatements`.

The proof uses the designated-target lemma of `ROM/Target.lean`, with the split of the run of
`ROM/Digit.lean` at the end of the phase before the adversary.

1. **Targets.** The tweak of an H point is its public seed and address (`ROM.hTweak`). The target
   at the address `A` is the derived sibling `first20(BLAKE2b-512(key = SK.prf, S || label || A))`
   (`siblingTarget`), read from the cache at the end of the phase.
2. **The target is sampled before the adversary runs.** The phase evaluates the tree on the path
   of every position, and with it every derived sibling that the event can name
   (`Bonsai.derivedSibling_of_structureAt`). So the table of the final cache, under which the
   event is read, gives the sibling the same value.
3. **The forged call is a fresh non-honest sample.** Verification evaluates it, so it is cached.
   No honest computation evaluates H at the address of a derived sibling
   (`Bonsai.offSibling_keyGen`, `offSibling_structureOn`, `offSibling_sign`), so its owner is the
   adversary or the final verification, and it was sampled after the phase.
4. **Bound.** `ROM.prEvent_bind_targetHit_le` with `ε = 2^-160`.

The sibling need not be unpredictable: signatures show it, and the bound holds for an adversary
that knows every sibling. So the proof does not use the hop for SK.prf.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

attribute [local irreducible] allPositions

namespace Sibling

/-- **The designated target of an H address**, under the hash family `H` for the seeds `k`: the
value that the key derives from SK.prf for that address. At the address of a derived sibling it is
that sibling. There is no target under another public seed. -/
def siblingTarget (H : Hashes Id) (k : Seeds) (w : Node × Address) : Option Node :=
  if w.1 = k.S then some (H.sibling k.skPrf k.S w.2).run else none

/-- `derivedSibling` is natural in the monad. -/
theorem derivedSibling_natural (S prf : Node) (p : Position) (h : ℕ) :
    Natural fun _ _ H => derivedSibling H S prf p h :=
  ⟨fun F H => map_derivedSibling F H S prf p h⟩

variable {mode : Mode} {A : Adversary}

/-- **An honestly sampled point is not an H call at the address of a derived sibling.** In a run
of the direct finish, every point that the log gives an honest owner differs from the point of
every call of H, under the public seed of the key, at the address of a derived sibling. -/
theorem ne_siblingCall_of_honest {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) {o : Owner} {point : Point}
    (hmem : (o, point) ∈ z.2.log) (ho : o.honest = true) (p : Position) {h : ℕ} (L R : Node)
    (hb : builtHeight z.1.sk.mode p.layer ≤ h) (hh : h < height p.layer) :
    point ≠ (Call.H z.1.sk.S (p.treeNode h 1) L R).point := by
  obtain ⟨hS, hmode⟩ := sk_S_mode_of_mem_support hz
  rcases honest_point_mem_trace natural_honestStructure hz (tableOf_agrees z.2.cache) hmem ho with
    ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨M, q, hq, rfl⟩
  · rw [hmode] at hb
    rw [hS]
    exact offSibling_keyGen _ _ _ _ q hq p h L R hb hh
  · exact offSibling_structureOn _ _ _ q hq p h L R hb hh
  · exact offSibling_sign _ _ _ q hq p h L R hb hh

/-- **The sibling preimage of the extraction theorem is a hit of the designated target.** Take a
run of the direct finish, split at the end of the phase before the adversary into the state `y.2`
and the rest. If the adversary wins by the preimage of a derived sibling, then a point sampled
after `y.2` by a query with a non-honest owner has, as its answer, the target of its tweak that
the cache of `y.2` designates. -/
theorem targetHit_of_residualWin
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumentedPrefix mode Digit.directPre)).run OwnedCache.empty))
    {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumentedSuffix A (fun _ => pure ()) y.1)).run y.2))
    (hres : ResidualWin .siblingPreimage z) :
    TargetHit Owner.honest hTweak nodeTag
      (siblingTarget (Hashes.ofTable (tableOf y.2.cache)) y.1.2.2.toSeeds) y.2 z.2 := by
  have hzd : z ∈ support (directRun mode A) := by
    unfold directRun
    rw [instrumented_eq_prefix_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
    exact ⟨y, hy, hz⟩
  obtain ⟨-, hcov, hhon, hstruct⟩ := Digit.directPrefix_facts hy
  have hsk : z.1.sk = y.1.2.2 := by
    have h := mem_support_of_mem_support_simulateQ_run _ _ _ hz
    simp only [instrumentedSuffix, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    rw [h]
  rw [← hsk] at hstruct ⊢
  have hf := tableOf_agrees z.2.cache
  have hf₁ := tableOf_agrees y.2.cache
  have hf' : y.2.cache.AgreesWithFn (tableOf z.2.cache) :=
    agreesWithFn_of_le (le_of_mem_support_run _ hz).2 hf
  obtain ⟨hwin, σ, hσ, hev⟩ := hres
  -- the verification of the forgery under the table of the final cache
  have hver : (verifySignature (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.publicKey z.1.M
      σ).run = true := by
    have hk := keyGen_tableOf hzd
    obtain ⟨hver, -⟩ := forgery_of_wins_instrumented hzd hwin hf
    obtain ⟨pk, σ', hpk, hσ', hvs⟩ := verify_run_true _ _ _ _ hver
    obtain rfl : (keyGen (Hashes.ofTable (tableOf z.2.cache)) z.1.K z.1.S mode).run.publicKey =
        pk := Option.some.inj ((Bonsai.SpecLemmas.PublicKey.decode_encode _).symm.trans hpk)
    obtain rfl : σ = σ' := Option.some.inj (hσ.symm.trans hσ')
    rw [hk] at hvs
    exact hvs
  -- the forged calls are cached
  have hforged := fun c hc => cached_of_verify_evaluated hzd hf hσ
    (forged_evaluated (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.publicKey z.1.M σ hver
      (c := c) hc)
  generalize positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
    z.1.M).run = J at hev hforged
  generalize forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R
    z.1.sk.publicKey z.1.M).run = indices at hev hforged
  generalize hH : Hashes.ofTable (tableOf z.2.cache) = H at hev hforged
  cases hev with
  | siblingPreimage ℓ j regular above below index preimage =>
    have hcached : (z.2.cache (Call.H z.1.sk.S
        ((pathPos J ℓ).treeNode (j + 1) ((pathPos J ℓ).leaf.toNat / 2 ^ (j.val + 1)))
        (Forged.treeChildren H z.1.sk.S (pathPos J ℓ) (Forged.signed H z.1.sk.S J indices σ ℓ)
          (sigLayer σ ℓ) j).1
        (Forged.treeChildren H z.1.sk.S (pathPos J ℓ) (Forged.signed H z.1.sk.S J indices σ ℓ)
          (sigLayer σ ℓ) j).2).point).isSome = true := hforged _ (.tree ℓ j)
    rw [index] at hcached
    revert preimage hcached
    generalize (Forged.treeChildren H z.1.sk.S (pathPos J ℓ)
      (Forged.signed H z.1.sk.S J indices σ ℓ) (sigLayer σ ℓ) j).1 = L
    generalize (Forged.treeChildren H z.1.sk.S (pathPos J ℓ)
      (Forged.signed H z.1.sk.S J indices σ ℓ) (sigLayer σ ℓ) j).2 = R
    intro preimage hcached
    subst hH
    have hb : builtHeight z.1.sk.mode (pathPos J ℓ).layer ≤ j + 1 := by
      rw [regular]
      exact above
    have hh : j.val + 1 < height (pathPos J ℓ).layer := by
      rw [pathPos_layer]
      exact below
    -- the phase before the adversary samples the derived sibling
    obtain ⟨v, hv⟩ := derivedSibling_of_structureAt
      (forM_option_mem hstruct (mem_allPositions J)) ℓ (h := j + 1)
      (by rw [pathPos_layer] at hb; exact hb) below
    have hvf : (derivedSibling (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S z.1.sk.skPrf
        (pathPos J ℓ) (j + 1)).run = v :=
      (derivedSibling_natural _ _ _ _).ofTable_of_ofCache hv hf'
    have hvf₁ : (derivedSibling (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.S z.1.sk.skPrf
        (pathPos J ℓ) (j + 1)).run = v :=
      (derivedSibling_natural _ _ _ _).ofTable_of_ofCache hv hf₁
    have htgt : siblingTarget (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (z.1.sk.S, (pathPos J ℓ).treeNode (j + 1) 1) = some v := by
      rw [siblingTarget, ite_eq_left rfl]
      exact congrArg some hvf₁
    -- the forged call is cached, with the value of the sibling as its answer
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hcached
    obtain rfl : u = v := (hf hu).symm.trans (Eq.trans preimage hvf)
    obtain ⟨o, ho⟩ := covered_of_mem_support_run _ hcov hz _ hcached
    cases hoh : o.honest with
    | false =>
      refine ⟨(o, _), ho, hoh, ?_, u, hu, _, hTweak_point _ _ _ _, htgt⟩
      exact (mem_log_of_mem_support_run _ hz _ ho).resolve_left fun hmem => by
        have := hhon _ hmem
        rw [hoh] at this
        cases this
    | true => exact absurd rfl (ne_siblingCall_of_honest hzd ho hoh (pathPos J ℓ) L R hb hh)

end Sibling

/-! ## The bound -/

/-- **The bound of the preimage of a derived sibling (L3P; hop G3 → G3.1; RB-L3P).** For an
adversary of cost at most `q`, in the run of the direct finish, the probability that the adversary
wins by an H output equal to a derived sibling, at the address of that sibling, is at most
`q / 2^160`. The constant of this class is 1. For a custody key the event is empty. This is the
field `residual` of `ROM.Pending` at the kind `siblingPreimage`. -/
theorem prEvent_residualWin_siblingPreimage_le {mode : Mode} {A : Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    Pr{let z ← directRun mode A}[ResidualWin .siblingPreimage z] ≤ q / 2 ^ 160 := by
  unfold directRun
  rw [instrumented_eq_prefix_bind]
  have h := prEvent_bind_targetHit_le (honest := Owner.honest) (tw := hTweak)
    (tag := nodeTag) (ε := 1 / 2 ^ 160) (fun point _ v => prEvent_nodeTag_le' point v)
    (instrumentedPrefix mode Digit.directPre) (instrumentedSuffix A fun _ => pure ()) (q := q)
    (Digit.isQueryBoundP_instrumentedSuffix hA _) logged_empty
    (fun x s₁ => Sibling.siblingTarget (Hashes.ofTable (tableOf s₁.cache)) x.2.2.toSeeds)
    (fun z => ResidualWin .siblingPreimage z)
    (fun y hy z hz hres => Sibling.targetHit_of_residualWin hy hz hres)
  rwa [mul_one_div] at h

/-- The field `siblingPreimage` of `ROM.OpenStatements` (RB-L3P), for every mode and with
`bSibling q qs = q / 2^160`. The hypotheses on the mode and on the signer are not used. -/
theorem siblingPreimage_regular (mode : Mode) : mode = .regular →
    ∀ (A : Adversary) (q qs : ℕ), SignerHyp mode qs → A.QueryBound q qs →
      Pr{let z ← directRun mode A}[ResidualWin .siblingPreimage z] ≤
        (fun q _ => q / 2 ^ 160 : ℕ → ℕ → ℝ≥0∞) q qs :=
  fun _ _ _ _ _ hA => prEvent_residualWin_siblingPreimage_le hA

end ROM
