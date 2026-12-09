import Refinement.Verify
import Refinement.SignerStatement
import Bonsai.SpecLemmas

/-!
# Refinement of the signer's one-time keys

The chains and the public key of a one-time key in `src/sign.rs`: `SigningKey::secret_chain`
computes `otsChainValue`, and `SigningKey::wots_public_key` computes `otsLeaf`.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-- The Rust signing key `signer` holds the seeds `k`: its hashes are prepared from the public
seed, and its secret seeds and mode are those of `k`. -/
structure KeyRel (signer : sign.SigningKey) (k : Seeds) : Prop where
  hashes : HashesRel signer.hashes k.S
  skSeed : node signer.sk_seed = k.skSeed
  skPrf : node signer.sk_prf = k.skPrf
  mode : modeOf signer.mode = k.mode

/-- A key whose hashes are `Hashes::new` of its public seed holds the seeds `seedsOf`. -/
theorem keyRel_seedsOf (signer : sign.SigningKey)
    (h : hash.Hashes.new signer.hashes.pk_seed = ok signer.hashes) :
    KeyRel signer (seedsOf signer) := by
  have hs := Refinement.Hashes.new_spec signer.hashes.pk_seed
  rw [h, WP.spec_ok] at hs
  exact ⟨hs, rfl, rfl, rfl⟩

/-- The loop of `SigningKey::secret_chain` equals `chain`, for every start and end. -/
@[step]
theorem secret_chain_loop_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (layer : Usize) (tree leaf : U32) (p : Position)
    (hk : PosRel { layer := layer, tree := tree, leaf := leaf } p) (chain : Usize)
    (value : Std.Array U8 20#usize) (lo hi : U32) :
    sign.SigningKey.secret_chain_loop { start := lo, «end» := hi } hashes layer tree leaf chain
      value ⦃ r =>
      node r = Id.run (Surface.Spec.chain Hashes.blake2 S p chain.val (node value)
        lo.val hi.val) ⦄ := by
  unfold sign.SigningKey.secret_chain_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize) =>
      hi.val - q.1.start.val)
    (inv := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize) =>
      q.1.end = hi ∧
      Id.run (Surface.Spec.chain Hashes.blake2 S p chain.val (node q.2) q.1.start.val hi.val) =
        Id.run (Surface.Spec.chain Hashes.blake2 S p chain.val (node value) lo.val hi.val))
  · rintro ⟨iter, v⟩ ⟨hend, heq⟩
    simp only at hend heq ⊢
    unfold sign.SigningKey.secret_chain_loop.body
    step*
    · have hlt : ¬ iter.start.val < iter.end.val := by
        intro h; simp [h] at o_post; simp_all
      rw [← heq, chain_done _ _ _ _ _ _ (by scalar_tac)]
    · have hlt : iter.start.val < iter.end.val := by
        by_contra h; simp [h] at o_post; simp_all
      simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨ho, hst⟩ := o_post
      obtain rfl : step = iter.start := by simp_all
      refine ⟨by simp_all, ?_, by scalar_tac⟩
      rw [← heq, Refinement.chain_succ S p chain.val (node v) iter.start.val hi.val
        (by scalar_tac), hst, value1_post]
      simp [Position.chainStep, hk.leaf, i3_post, u32_cast_usize, toUInt32_val, addrType]
  · exact ⟨rfl, rfl⟩

/-- `SigningKey::secret_chain` writes the value of a chain at step `stop`: the secret of the
chain advanced through the steps 0 to `stop - 1`. -/
@[step]
theorem secret_chain_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (chain : Usize) (stop : U32)
    (value : Std.Array U8 20#usize) :
    sign.SigningKey.secret_chain signer key chain stop value ⦃ r =>
      node r = Id.run (otsChainValue Hashes.blake2 k p chain.val stop.val) ⦄ := by
  unfold sign.SigningKey.secret_chain
  have hS := hsk.hashes
  step
  step with Position.address_spec key p hk
  step with Hashes.f_spec signer.hashes k.S hS address _ address_post
  step with secret_chain_loop_spec signer.hashes k.S hS key.layer key.tree key.leaf p hk chain
    value1 0#u32 stop
  rw [r_post, value1_post, otsChainValue_run]
  simp [otsSecret, Position.otsSecret, hk.leaf, i_post, u32_cast_usize, addrType, hsk.skSeed]

/-- The loop of `SigningKey::wots_public_key`, from a state that holds the first chain ends. -/
theorem wots_public_key_loop_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (endpoints : Std.Array (Std.Array U8 20#usize) 53#usize) (chain : Usize)
    (hc : chain.val ≤ 53)
    (hinv : ∀ j < chain.val, node endpoints.val[j]! =
      Id.run (otsChainValue Hashes.blake2 k p j 7)) :
    sign.SigningKey.wots_public_key_loop signer key endpoints chain ⦃ eps =>
      ∀ j < 53, node eps.val[j]! = Id.run (otsChainValue Hashes.blake2 k p j 7) ⦄ := by
  unfold sign.SigningKey.wots_public_key_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Std.Array (Std.Array U8 20#usize) 53#usize × Usize) => 53 - q.2.val)
    (inv := fun (q : Std.Array (Std.Array U8 20#usize) 53#usize × Usize) => q.2.val ≤ 53 ∧
      ∀ j < q.2.val, node q.1.val[j]! = Id.run (otsChainValue Hashes.blake2 k p j 7))
  · rintro ⟨endpoints, chain⟩ ⟨hc, hinv⟩
    simp only at hc hinv ⊢
    unfold sign.SigningKey.wots_public_key_loop.body
    simp only [wots_chains, wots_max_digit, bind_ok]
    by_cases hlt : chain < 53#usize
    · simp only [hlt, ↓reduceIte]
      step
      step with secret_chain_spec signer k hsk key p hk chain 7#u32 a
      step*
      have hl : chain.val < endpoints.val.length := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [index_mut_back_post, Std.Array.set_val_eq]
      by_cases hje : j = chain.val
      · subst hje
        rw [getElem!_set_self _ _ _ hl, a1_post]
      · rw [getElem!_set_ne _ _ _ _ (Ne.symm hje)]
        exact hinv j (by scalar_tac)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have h53 : chain.val = 53 := by scalar_tac
      intro j hj
      exact hinv j (by omega)
  · exact ⟨hc, hinv⟩

/-- `SigningKey::wots_public_key` is the one-time public key at the position, a leaf of the
hypertree. -/
@[step]
theorem wots_public_key_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) :
    sign.SigningKey.wots_public_key signer key ⦃ r =>
      node r = Id.run (otsLeaf Hashes.blake2 k p) ⦄ := by
  unfold sign.SigningKey.wots_public_key
  have hS := hsk.hashes
  simp only
  step with wots_public_key_loop_spec signer k hsk key p hk _ 0#usize (by simp) (by simp)
  step with compress_endpoints_spec signer.hashes k.S hS key p hk endpoints1
  rw [r_post, nodes_eq_ofFn endpoints1 _ endpoints1_post, otsLeaf_run]
  rfl

end Refinement
