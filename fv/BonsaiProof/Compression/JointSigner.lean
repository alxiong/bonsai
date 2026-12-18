import BonsaiProof.Compression.JointCells

/-!
# Signing from prepared chains and challenged leaves

Reuse the opening signer's success test and opening rule. The test runs with
dummy FORS secrets, so the read agreement below holds for any secret reader.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Joint

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM
  BonsaiProof.StandardModel.Fors BonsaiSpec.Security.Compression

/-- Chain reads from the memo, leaf reads from challenges. -/
noncomputable def cells (S : Node) (memo : Memo) (leaf fs : Address → Node) :=
  withFors (memoCellsM hashesX S (fun _ => zeroNode) memo).chainValue leaf fs

variable (mode : Mode) (S : Node) (sib : Address → Vector UInt8 64) (memo : Memo)

noncomputable def compute (leaf : Address → Node) (root : Node) : ComputeTail :=
  fun fs R D => (·.map fun d => d.signature.encode) <$>
    Cells.detailTail (hkX S (fun _ => zeroNode) sib) (cells S memo leaf fs)
      (keyOf (seeds0 mode S) root) 0 R D

noncomputable def signer (leaf : Address → Node) (root : Node) :=
  signFrom (compute mode S sib memo leaf root) mode S root

variable (H : Hashes Id) (sec : Address → Node)
  (hmemo : ∀ p, Counts.InHypertree p →
    memo p = some (honestAns (hk H S sec sib) (seeds0 mode S) p))
  (hne : ¬ ∃ p : Position, Live (seeds0 mode S) p ∧
    Honest.counter (hk H S sec sib) (seeds0 mode S) p = none)

noncomputable def stored (leaf fs : Address → Node) : Cells Id :=
  withFors (memoCells H S (fun _ => zeroNode) memo).chainValue leaf fs

theorem public_fors (fs : Address → Node) (J : UInt32) (idx : ForsIndices) :
    (Cells.forsSign (hk H S sec sib) (cellsO H mode S (otsOnly sec) sib (leafOf H S sec) fs)
        (seeds0 mode S) (position 0 J) idx).run.1 =
      (forsSign (hk H S sec sib) (seeds0 mode S) (position 0 J) idx).run.1 := by
  let K := hk H S sec sib
  let k := seeds0 mode S
  let C := cellsO H mode S (otsOnly sec) sib (leafOf H S sec) fs
  have hl : ∀ x, x < forsTrees * 2 ^ forsHeight →
      C.forsLeaf (position 0 J) x = (Cells.ofHashes K k).forsLeaf (position 0 J) x := by
    intro x hx
    rw [← memoCells_forsLeaf H mode S sec sec sib (fun _ => none) (fun _ _ => rfl)]
    change pure (leafOf H S sec ((position 0 J).forsNode 0 x)) = _
    rw [leafOf_eq _ _ _ (forsNode_mem_leafAddrs J hx)]
    rfl
  have ht := Cells.forsTree_congr_at (k := k) (PubSim.refl K _ _) _ hl
  rw [← Cells.forsSign_ofHashes]
  change Prod.fst <$> Cells.forsSign K C k (position 0 J) idx =
    (Prod.fst <$> Cells.forsSign K (Cells.ofHashes K k) k (position 0 J) idx)
  have hs : ∀ p x, (fun _ => ()) <$> C.forsSecret p x =
      (fun _ => ()) <$> (Cells.ofHashes K k).forsSecret p x := fun _ _ => rfl
  simp only [Cells.forsSign_fst, ht, hs]

include hmemo hne in
theorem stored_eq (fs : Address → Node) (root R : Node) (D : Vector UInt8 64) :
    Cells.detailTail (hk H S (fun _ => zeroNode) sib)
      (stored S memo H (leafOf H S sec) fs) (keyOf (seeds0 mode S) root) 0 R D =
    Cells.detailTail (hk H S (otsOnly sec) sib)
      (cellsO H mode S (otsOnly sec) sib (leafOf H S sec) fs)
        (keyOf (seeds0 mode S) root) 0 R D := by
  have he (s : Address → Node) (C : Cells Id) :
      cellTail (hk H S s sib) C (keyOf (seeds0 mode S) root) 0 R D =
      cellTail (hk H S sec sib) C (keyOf (seeds0 mode S) root) 0 R D :=
    cellTail_congr (H := hk H S sec sib) (H' := hk H S s sib) C (keyOf (seeds0 mode S) root) (treeRoles_hk H mode S s sec sib)
      (fun p V => (otsCounter_hk H S s sib p V).trans (otsCounter_hk H S sec sib p V).symm) _ _ _
  refine (he (fun _ => zeroNode) (stored S memo H (leafOf H S sec) fs)).trans
    (Eq.trans ?_ (he (otsOnly sec) (cellsO H mode S (otsOnly sec) sib (leafOf H S sec) fs)).symm)
  apply cellTail_eq_of_reads
  · exact Cells.forsSign_congr_leaves (TreeRoles.refl _ _) _ (fun _ => rfl) (fun _ => rfl) _
  · exact public_fors mode S sib H sec fs _ _
  · exact fun p i t _ => (treeSim_otsOnly H mode S sec sib).otsChainValue_eq p i t
  · exact memoCells_end H mode S (fun _ => zeroNode) sec sib memo hmemo hne
  · exact memoCells_digit H mode S (fun _ => zeroNode) sec sib memo hmemo

variable (g : Table)
  (hm : ∀ p, Counts.InHypertree p →
    memo p = some (honestAns (hk (hashesAt g) S sec sib) (seeds0 mode S) p))
  (hn : ¬ ∃ p : Position, Live (seeds0 mode S) p ∧
    Honest.counter (hk (hashesAt g) S sec sib) (seeds0 mode S) p = none)

include hm hn in
theorem eval_compute (fs : Address → Node) (root R : Node) (D : Vector UInt8 64) :
    simulateQ (evalAt g) (compute mode S sib memo (leafOf (hashesAt g) S sec) root fs R D) =
    simulateQ (evalAt g) (tailCX mode S (otsOnly sec) sib (leafOf (hashesAt g) S sec) fs root R D) := by
  have hc (leaf : Address → Node) :
      (cells S memo leaf fs).map (simulateQ' (evalAt g)) =
      (stored S memo (hashesAt g) leaf fs).map (MonadHom.pure ProbComp) := by
    simp only [cells, stored, withFors, Cells.map, memoCellsM, memoCells, simulateQ_pure]
    rfl
  rw [simulateQ_evalAt_tailCX, compute, ← simulateQ'_apply, MonadHom.mmap_map,
    map_cells_detailTailO, hkX_map, hc, lifted, ← map_cells_detailTailO,
    stored_eq mode S sib memo _ sec hm hn]
  simp

include hm hn in
theorem eval_signer (secO : LIdx → Node) (root : Node) (M : Bytes) (c : prfSpec.QueryCache) :
    simulateQ (opRealG g S secO)
      ((signer mode S sib memo (leafOf (hashesAt g) S sec) root M).run c) =
    simulateQ (opRealG g S secO)
      ((sgnOX mode S (otsOnly sec) sib (leafOf (hashesAt g) S sec) root M).run c) := by
  simp only [signer, sgnOX, signFrom, StateT.run_mk, simulateQ_bind]
  refine bind_congr fun w => ?_
  rcases w with ⟨_ | rR, c'⟩
  · rfl
  · simp only [tailFrom, apply_ite (simulateQ (opRealG g S secO)), simulateQ_map, simulateQ_bind, opRealG_liftO,
      eval_compute mode S sib memo sec g hm hn]

end BonsaiProof.Compression.Joint
