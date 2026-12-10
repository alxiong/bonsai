import ROM.Bridge
import Bonsai.T6B

/-!
# T7-B, compositional

T6-B with the generic bounds substituted.

Plan: `fv/plans/proof-compositional.md`.

**The experiments agree.** `experiment_eq_simulateQ`: the standard-model experiment
`Bonsai.T6B.experiment` for the hash family of a table `f` is the experiment of
`Surface/Games.lean` with uniform sampling passed on and every hash query answered by `f`. Every
hash family is the hash family of a table (`ofTable_query`), so this covers every `H : Hashes Id`
(`experiment_eq_simulateQ_query`). `advantage_eq_prEvent_simulateQ` is the same for the
advantage.
-/

open OracleSpec OracleComp

namespace ROM.T7B

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

/-- The table of a hash family: the answer at a point is the value of its primitive. -/
def tableOf (H : Hashes Id) : QueryImpl hashSpec Id := ⟨fun point => H.query point⟩

/-- Every hash family is the hash family of its table. -/
theorem ofTable_query (H : Hashes Id) : Hashes.ofTable (tableOf H) = H := rfl

/-- The hash family of a table evaluates a point to the entry of the table. -/
theorem query_ofTable (f : QueryImpl hashSpec Id) (point : Point) :
    (Hashes.ofTable f).query point = f point := by
  cases point <;> rfl

/-- The adversary of `Surface/Games.lean` as an adversary of the standard-model experiment: the
same program. -/
def toStandard (A : Games.Adversary) : T6B.Adversary := ⟨A.main⟩

/-- **The standard-model experiment is the experiment of `Surface/Games.lean` with every hash
query answered by the table.** Uniform sampling is passed on. -/
theorem experiment_eq_simulateQ (f : QueryImpl hashSpec Id) (mode : Mode) (A : Games.Adversary) :
    T6B.experiment (Hashes.ofTable f) mode (toStandard A) =
      simulateQ (unifFwdAnswerImpl f) (Games.experiment mode A) := by
  have hk : ∀ K S, simulateQ (unifFwdAnswerImpl f) (keyGen Hashes.oracle ⟨K⟩ S mode) =
      pure (keyGen (Hashes.ofTable f) ⟨K⟩ S mode).run :=
    fun K S => (natural_keyGen ⟨K⟩ S mode).simulateQ_oracle_table f
  have hv : ∀ pk M sig, simulateQ (unifFwdAnswerImpl f) (verify Hashes.oracle pk M sig) =
      pure (verify (Hashes.ofTable f) pk M sig).run :=
    fun pk M sig => (natural_verify pk M sig).simulateQ_oracle_table f
  have hs : ∀ sk M, simulateQ (unifFwdAnswerImpl f) (signingOracle sk M) =
      pure (((sign (Hashes.ofTable f) sk M).run).map Signature.encode) := fun sk M => by
    have h : signingOracle sk M = (·.map Signature.encode) <$> sign Hashes.oracle sk M := by
      simp [signingOracle]
    rw [h]
    exact (natural_signingOracle sk M).simulateQ_oracle_table f
  have ha : ∀ sk : SecretKey,
      simulateQ (unifFwdAnswerImpl f)
        (runWithLoggedOracle (signingOracle sk) (A.main sk.publicKey.encode)) =
      (simulateQ (T6B.advImpl (QueryImpl.id' unifSpec) (Hashes.ofTable f) fun M =>
        pure (((sign (Hashes.ofTable f) sk M).run).map Signature.encode))
        (A.main sk.publicKey.encode)).run := fun sk => by
    rw [runWithLoggedOracle_def, QueryImpl.simulateQ_writerTMapBase_run]
    congr 2
    ext t : 1
    apply WriterT.ext
    rcases t with (n | point) | M
    · simp [T6B.advImpl, unifFwdAnswerImpl]
    · simp [T6B.advImpl, T6B.hashImpl, unifFwdAnswerImpl, query_ofTable]
      rfl
    · simp [T6B.advImpl, hs]
  simp only [Games.experiment, T6B.experiment, toStandard, simulateQ_bind,
    simulateQ_unifFwdAnswerImpl_liftM, hk, hv, ha, pure_bind, simulateQ_pure]

/-- The standard-model experiment for a hash family `H` is the experiment of
`Surface/Games.lean` with every hash query answered by `H`. -/
theorem experiment_eq_simulateQ_query (H : Hashes Id) (mode : Mode) (A : Games.Adversary) :
    T6B.experiment H mode (toStandard A) =
      simulateQ (unifFwdAnswerImpl (tableOf H)) (Games.experiment mode A) := by
  rw [← experiment_eq_simulateQ, ofTable_query]

/-- The standard-model advantage against the hash family of a table is the probability that the
adversary wins the experiment of `Surface/Games.lean` with every hash query answered by the
table. -/
theorem advantage_eq_prEvent_simulateQ (f : QueryImpl hashSpec Id) (mode : Mode)
    (A : Games.Adversary) :
    T6B.advantage (Hashes.ofTable f) mode (toStandard A) =
      Pr{let win ← simulateQ (unifFwdAnswerImpl f) (Games.experiment mode A)}[win = true] := by
  rw [T6B.advantage, experiment_eq_simulateQ]

end ROM.T7B
