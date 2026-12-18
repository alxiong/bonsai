import BonsaiProof.Compression.OpenTwin

/-!
# T-openPRE in the compression model: the signer of the twin

The signer of the second stage of `redOpen` (`sgnO` of T6) reads its FORS leaves from the
targets and asks for a FORS secret through the opening oracle. The signer of the twin is its copy
over the oracles of the twin: the randomizer search, the digest and the signing after the
randomizer hash by honest hash queries, the FORS leaves are read from the challenges, and the
FORS secrets are opening queries. It makes no evaluation of F at a FORS leaf.

- `map_cells_detailTailO`: `Cells.detailTail` commutes with monad morphisms.
- `cellsOX`, `tailCX`, `attNX`, `searchX`: the cells, the signing after the randomizer, the
  attempt and the randomizer search with honest hash queries. Under a table they are those of
  T6 (`cellsOX_map`, `simulateQ_evalAt_tailCX`, `simulateQ_evalAt_digestX`,
  `simulateQ_evalAt_attNX`, `evalS_searchX`).
- `openN`, `tailOX`, `sgnOX`: an opening by the position of a leaf in `leafAddrs`, the signing
  after the randomizer with the openings, and the signer of the twin.
- `simulateQ_tailOX`, `simulateQ_sgnOX_run`: **under any handler that evaluates the oracles of
  the proof at a table**, the signer is the lazily sampled randomizer search of `game3` followed
  by `tailC` of T6 with the openings of the handler.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiSpec.Security.Notions BonsaiProof.Scheme
  BonsaiProof.StandardModel BonsaiProof.StandardModel.Fors BonsaiProof.ROM

theorem map_cells_detailTailO {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m]
    [LawfulMonad n] (F : m →ᵐ n) (H : Hashes m) (C : Cells m) (sk : SecretKey) (rc : UInt32)
    (R : Node) (D : Vector UInt8 64) :
    F (Cells.detailTail H C sk rc R D) = Cells.detailTail (H.map F) (C.map F) sk rc R D := by
  natural [Cells.detailTail]

/-- Keep the chain reader and supply FORS reads by address. During preparation and
the success test the secret reader can be a dummy. -/
def withFors {m : Type → Type} [Monad m] (chain : Position → ℕ → ℕ → m Node)
    (leaf fs : Address → Node) : Cells m where
  chainValue := chain
  forsSecret p x := pure (fs (p.forsNode 0 x))
  forsLeaf p x := pure (leaf (p.forsNode 0 x))

/-- The cells of the signer of the twin: the chain values by honest hash queries, the FORS leaves
`leaf` and the FORS secrets `fs` by the address of the leaf. -/
noncomputable def cellsOX (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf fs : Address → Node) : Cells (OracleComp xSpec) :=
  withFors (otsChainValue (hkX S sec sib) (seeds0 mode S)) leaf fs

theorem cellsOX_map (g : Table) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf fs : Address → Node) :
    (cellsOX mode S sec sib leaf fs).map (simulateQ' (evalAt g)) =
      (cellsO (hashesAt g) mode S sec sib leaf fs).map (MonadHom.pure ProbComp) := by
  simp only [Cells.map, cellsOX, withFors, cellsO, Cells.mk.injEq]
  refine ⟨funext fun p => funext fun i => funext fun t => ?_, rfl, rfl⟩
  rw [← simulateQ'_apply, map_otsChainValue, hkX_map, lifted, ← map_otsChainValue]

/-- `tailC` of T6 with honest hash queries, at the root `root` and the digest `D`. -/
noncomputable def tailCX (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf fs : Address → Node) (root R : Node)
    (D : Vector UInt8 64) : OracleComp xSpec (Option Bytes) :=
  (·.map fun d => d.signature.encode) <$> Cells.detailTail (hkX S sec sib)
    (cellsOX mode S sec sib leaf fs) (keyOf (seeds0 mode S) root) 0 R D

theorem simulateQ_evalAt_tailCX (g : Table) (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf fs : Address → Node) (root R : Node)
    (D : Vector UInt8 64) :
    simulateQ (evalAt g) (tailCX mode S sec sib leaf fs root R D) =
      pure (((Cells.detailTail (hk (hashesAt g) S sec sib)
        (cellsO (hashesAt g) mode S sec sib leaf fs) (keyOf (seeds0 mode S) root) 0 R D).run).map
          fun d => d.signature.encode) := by
  rw [tailCX, ← simulateQ'_apply, MonadHom.mmap_map, map_cells_detailTailO, hkX_map,
    cellsOX_map, lifted, ← map_cells_detailTailO]
  simp

theorem simulateQ_evalAt_digestX (g : Table) (R : Node) (pk : PublicKey) (M : Bytes) :
    simulateQ (evalAt g) (messageDigest hashesX R pk M) = pure (digest (hashesAt g) R pk M) := by
  rw [← simulateQ'_apply, map_messageDigest, map_hashesX, lifted, ← map_messageDigest]
  rfl


/-- `attN` of T6 with honest hash queries. -/
noncomputable def attNX (mode : Mode) (pk : PublicKey) (M : Bytes) (R : Node) :
    OracleComp xSpec (Option Node) :=
  (fun D => if acceptsPosition mode (positionJ D) then some R else none) <$>
    messageDigest hashesX R pk M

theorem simulateQ_evalAt_attNX (g : Table) (mode : Mode) (pk : PublicKey) (M : Bytes)
    (R : Node) : simulateQ (evalAt g) (attNX mode pk M R) =
      pure (Itsr.attN (hashesAt g) mode pk M R) := by
  rw [attNX, simulateQ_map, simulateQ_evalAt_digestX, map_pure]
  rfl

/-- The randomizer search of `game3` over the lazily sampled values, with the digests by honest
hash queries. -/
noncomputable def searchX (mode : Mode) (S : Node) (pk : PublicKey) (M : Bytes) :
    StateT prfSpec.QueryCache (OracleComp xSpec) (Option (UInt32 × Node)) :=
  searchFrom (fun j => lazyPrf (Itsr.randInput S M j) >>= fun v =>
    (liftM (attNX mode pk M (first20 v)) : StateT prfSpec.QueryCache (OracleComp xSpec) _))
    (2 ^ 32) 0

theorem evalS_searchX (g : Table) (mode : Mode) (S : Node) (pk : PublicKey) (M : Bytes) :
    evalS g _ (searchX mode S pk M) = Itsr.lazySearch (Itsr.randInput S M)
      (fun v => Itsr.attN (hashesAt g) mode pk M (first20 v)) (2 ^ 32) 0 := by
  rw [searchX, map_searchFrom]
  refine congrArg (fun f => searchFrom f (2 ^ 32) 0) (funext fun j => ?_)
  rw [MonadHom.mmap_bind, evalS_lazyPrf, map_eq_bind_pure_comp]
  refine bind_congr fun v => ?_
  rw [evalS_liftM, simulateQ_evalAt_attNX]
  rfl

/-- An opening query by the position of a leaf in `leafAddrs`; `none` off the list. -/
noncomputable def openN (k : ℕ) : OracleComp xoSpec (Option Node) :=
  if h : k < leafAddrs.length then liftM (xoSpec.query (.inr (.inr ⟨k, h⟩))) else pure none

/-- The two signers differ only in the implementation of the signing tail. -/
abbrev ComputeTail := (Address → Node) → Node → Vector UInt8 64 → OracleComp xSpec (Option Bytes)

/-- Test success with dummy secrets before opening any of the selected leaves. -/
noncomputable def tailFrom (compute : ComputeTail) (S root : Node) (M : Bytes)
    (R : Node) : OracleComp xoSpec (Option Bytes) := do
  let D ← liftO (messageDigest hashesX R ⟨S, root⟩ M)
  let d₀ ← liftO (compute (fun _ => zeroNode) R D)
  if d₀.isSome then do
    let zs ← (openAddrs D).mapM fun A => openN (leafAddrs.idxOf A)
    liftO (compute (fsOf ((openAddrs D).zip zs)) R D)
  else pure none

noncomputable def signFrom (compute : ComputeTail) (mode : Mode) (S root : Node) (M : Bytes) :
    StateT prfSpec.QueryCache (OracleComp xoSpec) (Option Bytes) :=
  StateT.mk fun c => do
    let w ← liftO ((searchX mode S ⟨S, root⟩ M).run c)
    match w.1 with
    | none => pure (none, w.2)
    | some rR => (fun a => (a, w.2)) <$> tailFrom compute S root M rR.2

noncomputable abbrev tailOX (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf : Address → Node) (root : Node) :=
  tailFrom (fun fs => tailCX mode S sec sib leaf fs root) S root

noncomputable def sgnOX (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf : Address → Node) (root : Node) :=
  signFrom (fun fs => tailCX mode S sec sib leaf fs root) mode S root

section Under

variable {N : Type → Type} [Monad N] [LawfulMonad N] (Hd : QueryImpl xoSpec N)
  (Lf : ProbComp →ᵐ N) (g : Table)
  (hlift : ∀ {α : Type} (x : OracleComp xSpec α),
    simulateQ Hd (liftO x) = Lf (simulateQ (evalAt g) x))
include hlift

theorem simulateQ_tailOX (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf : Address → Node) (M : Bytes) (R : Node) :
    simulateQ Hd (tailOX mode S sec sib leaf (Itsr.rootOf (hashesAt g) mode S sec sib) M R) =
      if (tailC (hashesAt g) mode S sec sib leaf (fun _ => zeroNode) M R).isSome then
        (fun zs => tailC (hashesAt g) mode S sec sib leaf
          (fsOf ((openAddrs (digest (hashesAt g) R ⟨S, Itsr.rootOf (hashesAt g) mode S sec sib⟩
            M)).zip zs)) M R) <$>
          (openAddrs (digest (hashesAt g) R ⟨S, Itsr.rootOf (hashesAt g) mode S sec sib⟩ M)).mapM
            fun A => simulateQ Hd (openN (leafAddrs.idxOf A))
      else pure none := by
  simp only [tailOX, tailFrom, simulateQ_bind, hlift, simulateQ_evalAt_digestX, simulateQ_evalAt_tailCX,
    MonadHom.mmap_pure, pure_bind]
  unfold tailC
  split_ifs with h
  · simp only [simulateQ_bind, simulateQ_list_mapM, hlift, simulateQ_evalAt_tailCX,
      MonadHom.mmap_pure, map_eq_bind_pure_comp]
    rfl
  · simp

theorem simulateQ_sgnOX_run (mode : Mode) (S : Node) (sec : Address → Node)
    (sib : Address → Vector UInt8 64) (leaf : Address → Node) (M : Bytes)
    (c : prfSpec.QueryCache) :
    simulateQ Hd ((sgnOX mode S sec sib leaf (Itsr.rootOf (hashesAt g) mode S sec sib) M).run c) =
      Lf ((Itsr.lazySearch (Itsr.randInput S M) (fun v => Itsr.attN (hashesAt g) mode
        ⟨S, Itsr.rootOf (hashesAt g) mode S sec sib⟩ M (first20 v)) (2 ^ 32) 0).run c) >>= fun w =>
        match w.1 with
        | none => pure (none, w.2)
        | some rR => (fun a => (a, w.2)) <$>
            simulateQ Hd (tailOX mode S sec sib leaf (Itsr.rootOf (hashesAt g) mode S sec sib) M rR.2) := by
  rw [sgnOX, signFrom, StateT.run_mk, simulateQ_bind, hlift, ← StateT.run_mapHom]
  change Lf ((evalS g _ (searchX mode S _ M)).run c) >>= _ = _
  rw [evalS_searchX]
  refine bind_congr fun w => ?_
  rcases w with ⟨_ | rR, c'⟩
  · simp
  · simp [tailOX]

end Under

end BonsaiProof.Compression
