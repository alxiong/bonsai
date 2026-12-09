import ROM.JointPotential
import ROM.CollisionBound
import ROM.Sibling
import ROM.CoverageBound
import Roadmap.Attr

/-!
# Shared budget: the events of the run that share one query budget

The events of the direct finish that are hits of a value fixed before the adversary runs, by a
fresh answer to a query of the adversary or of the final verification, bounded together: every
such query is charged once.

Plan: `fv/plans/proof-shared-budget.md` (accounting); `fv/plans/proof-direct.md` (the run of the
direct finish; generic lemmas by kind of event); `fv/plans/lemmas.md` (R1, R5).

The declarations other than the two headlines are in the namespace `ROM.Shared`.

**Headlines.**

- `prEvent_targetWin_le`, both key modes: the probability that the adversary's output shows a
  collision of F, H or T, a digit-hash collision or the preimage of a derived sibling is at most
  `q / 2^160`. The direct finish bounds the three classes by `q / 2^160` each
  (`ROM.prEvent_collisionWin_le`, `ROM.prEvent_residualWin_digitCollision_le`,
  `ROM.prEvent_residualWin_siblingPreimage_le`).
- `prEvent_targetWin_or_guess_le`, custody keys: the same three events, or a guessed randomizer
  (`ROM.Coverage.linkG`, the second event of `ROM.Coverage.events_of_coveredWin`), with
  probability at most `q / 2^160`.

**One target per point.** At the end of the phase before the adversary, the state `s₁` fixes at
most one target node for every point (`jointTarget`):

1. at a digit-hash point, the digit hash of the accepted counter of the one-time key with that
   address (`ROM.Digit.digitTarget`);
2. at a point of H at the address of a derived sibling, the value of that sibling (`sibTarget`,
   which is `ROM.Sibling.siblingTarget` at these addresses only);
3. at any other point of F, H or T, the node at the point with the same role and address that
   `s₁` holds (`collTarget`).

A digit-hash point is no point of F, H or T (`blake2s_of_decode_G`, R1), and no honest
computation evaluates H at the address of a derived sibling
(`ROM.Sibling.ne_siblingCall_of_honest`), so each of the three events is a fresh answer of a
non-honest query whose node is the target of its point (`freshHit_of_targetWin`): the forged call
is cached, it was not sampled by an honest owner (R5, `ROM.honestUnique_instrumented`), and so it
was sampled after the phase.

**The guessed randomizer.** The pairs of `linkG` are a randomizer point of the signing oracle and
an older point of the first digest stage I that the adversary sampled, and each such point of I
is in at most one pair. A message-dependent point (randomizer, I, D) has no target (`JointHit`
excludes it), so the potential of the targets charges the non-honest samples at the other points
and the potential of the pairs those at points of I (`count_le`).
`ROM.prEvent_freshHit_or_pairHit_le` adds the two potentials.

**Regular keys.** `ROM/SharedRegular.lean` charges the accepted randomizers of a regular key and
the target hits to one budget in the same way: the potential of the accepted randomizers grows
only at the points of the digest D.

**What does not share the budget.** The hidden-input events and the query keyed by SK.prf are
bounded in other experiments (the label games, the oblivious oracle), and the covered digests
have a rate that depends on the signing history. `fv/plans/proof-shared-budget.md` states why
each stays additive.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai Bonsai.Coverage

attribute [local irreducible] allPositions

namespace Shared

/-! ## A digit-hash point is a point of BLAKE2s (R1) -/

section Shape

open Bonsai.Enc

variable {α β : Type}

/-- Every value that the reader `p` returns satisfies `Q`. -/
def Returns (Q : α → Prop) (p : Reader α) : Prop := ∀ l a r, p l = some (a, r) → Q a

theorem returns_pure {Q : α → Prop} {a : α} (h : Q a) : Returns Q (pure a : Reader α) := by
  intro l b r hb
  rw [Reader.pure_apply] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  exact h

theorem returns_bind {Q : β → Prop} {p : Reader α} {f : α → Reader β}
    (h : ∀ a, Returns Q (f a)) : Returns Q (p >>= f) := by
  intro l b r hb
  cases hp : p l with
  | none =>
    rw [Reader.bind_none hp] at hb
    cases hb
  | some ar =>
    obtain ⟨a, r'⟩ := ar
    rw [Reader.bind_apply hp] at hb
    exact h a _ _ _ hb

theorem Returns.run {Q : α → Prop} {p : Reader α} (h : Returns Q p) {l : List UInt8} {a : α}
    (hr : Reader.run p l = some a) : Q a := by
  unfold Reader.run at hr
  split at hr
  · rename_i a' hp
    obtain rfl := Option.some.inj hr
    exact h _ _ _ hp
  · cases hr

/-- A value of the first of two alternatives, or of the second. -/
theorem orElse_cases {x y : Option α} {a : α} (h : (x <|> y) = some a) :
    x = some a ∨ y = some a := by
  cases x with
  | none => exact .inr (by simpa using h)
  | some b => exact .inl (by simpa using h)

/-- The decoder of the points of the 64-byte primitives returns no digit-hash call. -/
theorem role_ne_G_of_decode {S₀ : Node} {p : Point} (hp : Coverage.is64 p = true) {c : Call}
    (h : Enc.decode S₀ p = some c) : Enc.role c ≠ .G := by
  have hD : Returns (fun c => Enc.role c ≠ .G) parseD := by
    unfold parseD
    repeat (first | exact returns_pure (by simp [Enc.role]) | refine returns_bind fun _ => ?_)
  have hT : Returns (fun c => Enc.role c ≠ .G) (parseT S₀) := by
    unfold parseT
    repeat (first | exact returns_pure (by simp [Enc.role]) | refine returns_bind fun _ => ?_)
  have hI : Returns (fun c => Enc.role c ≠ .G) parseI := by
    unfold parseI
    repeat (first | exact returns_pure (by simp [Enc.role]) | refine returns_bind fun _ => ?_)
  cases p with
  | blake2s i => cases hp
  | blake2b i =>
    have h' : decodeBlake2b S₀ i.toList = some c := h
    unfold decodeBlake2b at h'
    split_ifs at h'
    · obtain rfl := Option.some.inj h'
      simp [Enc.role]
    · exact hD.run h'
    · rcases orElse_cases h' with h' | h'
      · exact hT.run h'
      · exact hI.run h'
  | blake2bKey40 K i =>
    have h' : Reader.run (parseSeed K) i.toList = some c := h
    refine Returns.run (Q := fun c => Enc.role c ≠ .G) ?_ h'
    unfold parseSeed
    repeat (first | exact returns_pure (by simp [Enc.role]) | refine returns_bind fun _ => ?_)
  | blake2bKey20 prf i =>
    have h' : (Reader.run (parseSibling prf) i.toList <|>
        Reader.run (parseRandomizer prf) i.toList) = some c := h
    rcases orElse_cases h' with h' | h'
    · refine Returns.run (Q := fun c => Enc.role c ≠ .G) ?_ h'
      unfold parseSibling
      repeat (first | exact returns_pure (by simp [Enc.role]) | refine returns_bind fun _ => ?_)
    · refine Returns.run (Q := fun c => Enc.role c ≠ .G) ?_ h'
      unfold parseRandomizer
      repeat (first | exact returns_pure (by simp [Enc.role]) | refine returns_bind fun _ => ?_)

/-- **A point that decodes to a digit-hash call is a point of BLAKE2s** (R1), relative to every
public seed. -/
theorem blake2s_of_decode_G {S₀ : Node} {p : Point} {S : Node} {A : Address} {V : Node}
    {c : UInt32} (h : Enc.decode S₀ p = some (.G S A V c)) : ∃ i, p = .blake2s i := by
  cases hp : Coverage.is64 p with
  | true => exact absurd rfl (role_ne_G_of_decode hp h)
  | false =>
    cases p with
    | blake2s i => exact ⟨i, rfl⟩
    | blake2b i => cases hp
    | blake2bKey40 K i => cases hp
    | blake2bKey20 prf i => cases hp

end Shape

/-! ## Points with a target are not message-dependent points -/

section Classes

variable {S : Node} {p : Point}

/-- A digit-hash point decodes to a digit-hash call relative to every public seed. -/
theorem decode_of_digitTweak {w : Node × Address} (h : Digit.digitTweak p = some w) :
    ∃ i V c, p = .blake2s i ∧ Enc.decode S (.blake2s i) = some (.G w.1 w.2 V c) := by
  unfold Digit.digitTweak at h
  split at h
  · rename_i S' A V c hdec
    obtain rfl := Option.some.inj h
    obtain ⟨i, rfl⟩ := blake2s_of_decode_G hdec
    exact ⟨i, V, c, rfl, hdec⟩
  · cases h

/-- A point of H decodes to a call of H relative to every public seed. -/
theorem decode_of_hTweak {w : Node × Address} (h : Sibling.hTweak p = some w) :
    ∃ i L R, p = .blake2s i ∧ Enc.decode S (.blake2s i) = some (.H w.1 w.2 L R) := by
  cases p with
  | blake2s i =>
    change (match Enc.decode Enc.zeroNode (.blake2s i) with
      | some (.H S A _ _) => some (S, A)
      | _ => none) = some w at h
    split at h
    · rename_i S' A L R hdec
      obtain rfl := Option.some.inj h
      exact ⟨i, L, R, rfl, hdec⟩
    · cases h
  | blake2b i => cases h
  | blake2bKey40 K i => cases h
  | blake2bKey20 prf i => cases h

theorem not_msg_of_digitTweak {w : Node × Address} (h : Digit.digitTweak p = some w) :
    isMsgPoint S p = false := by
  obtain ⟨i, V, c, rfl, hdec⟩ := decode_of_digitTweak (S := S) h
  simp [isMsgPoint, pointRole, hdec, Enc.role]

theorem not_msg_of_hTweak {w : Node × Address} (h : Sibling.hTweak p = some w) :
    isMsgPoint S p = false := by
  obtain ⟨i, L, R, rfl, hdec⟩ := decode_of_hTweak (S := S) h
  simp [isMsgPoint, pointRole, hdec, Enc.role]

theorem digitTweak_of_hTweak {w : Node × Address} (h : Sibling.hTweak p = some w) :
    Digit.digitTweak p = none := by
  obtain ⟨i, L, R, rfl, hdec⟩ := decode_of_hTweak (S := Enc.zeroNode) h
  simp [Digit.digitTweak, hdec]

theorem not_msg_of_callTweak (h : (callTweak S p).isSome = true) : isMsgPoint S p = false := by
  cases hdec : Enc.decode S p with
  | none => simp [callTweak, hdec] at h
  | some c => cases c <;> simp_all [isMsgPoint, pointRole, callTweak, Enc.role]

theorem digitTweak_of_callTweak (h : (callTweak S p).isSome = true) :
    Digit.digitTweak p = none := by
  cases hd : Digit.digitTweak p with
  | none => rfl
  | some w =>
    obtain ⟨i, V, c, rfl, hdec⟩ := decode_of_digitTweak (S := S) hd
    simp [callTweak, hdec] at h

/-- A point of the first digest stage is a message-dependent point. -/
theorem isMsgPoint_of_iArgs {a : Node × Bytes} (h : Coverage.iArgs S p = some a) :
    isMsgPoint S p = true := by
  unfold Coverage.iArgs at h
  split at h
  · rename_i hd
    simp [isMsgPoint, pointRole, hd, Enc.role]
  · cases h

end Classes

/-! ## The joint target -/

open Classical in
/-- **The target at the address of a derived sibling**: `ROM.Sibling.siblingTarget`, at the
addresses of the derived siblings of the key only. No honest computation evaluates H at such an
address. -/
noncomputable def sibTarget (H : Hashes Id) (sk : SecretKey) (w : Node × Address) : Option Node :=
  if ∃ (p : Position) (h : ℕ), builtHeight sk.mode p.layer ≤ h ∧ h < height p.layer ∧
      w.2 = p.treeNode h 1 then
    Sibling.siblingTarget H sk.toSeeds w
  else none

/-- **The collision target of a point**: the node at a logged point of the state `s₁` with the
role and address of the point, for a point of F, H or T under the public seed `S`. -/
def collTarget (S : Node) (s₁ : OwnedCache Owner hashSpec) (p : Point) : Option Node :=
  (callTweak S p).bind fun w =>
    (s₁.log.find? fun e => decide (callTweak S e.2 = some w)).bind fun e =>
      (s₁.cache e.2).map (nodeTag e.2)

/-- **The joint target of a point**, designated by the state `s₁` at the end of the phase before
the adversary, for the key `sk`: the digit hash of the accepted counter at a digit-hash point,
the derived sibling at a point of H at its address, and otherwise the node at the point of `s₁`
with the same role and address. -/
noncomputable def jointTarget (sk : SecretKey) (s₁ : OwnedCache Owner hashSpec) (p : Point) :
    Option Node :=
  match (Digit.digitTweak p).bind
      (Digit.digitTarget (Hashes.ofTable (tableOf s₁.cache)) sk.toSeeds) with
  | some v => some v
  | none =>
    match (Sibling.hTweak p).bind (sibTarget (Hashes.ofTable (tableOf s₁.cache)) sk) with
    | some v => some v
    | none => collTarget sk.S s₁ p

/-- **A hit of the joint target.** The node of the answer `u` at the point `t` is the joint
target of `t`, and `t` is not a message-dependent point: no point of a randomizer, of the first
digest stage I or of the digest D. -/
def JointHit (sk : SecretKey) (s₁ : OwnedCache Owner hashSpec) (t : Point)
    (u : hashSpec.Range t) : Prop :=
  isMsgPoint sk.S t = false ∧ jointTarget sk s₁ t = some (nodeTag t u)

variable {sk : SecretKey} {s₁ : OwnedCache Owner hashSpec} {p : Point} {v : Node}

theorem jointTarget_of_digit
    (hd : (Digit.digitTweak p).bind
      (Digit.digitTarget (Hashes.ofTable (tableOf s₁.cache)) sk.toSeeds) = some v) :
    jointTarget sk s₁ p = some v := by
  simp only [jointTarget, hd]

theorem jointTarget_of_sibling (hd : Digit.digitTweak p = none)
    (hs : (Sibling.hTweak p).bind (sibTarget (Hashes.ofTable (tableOf s₁.cache)) sk) = some v) :
    jointTarget sk s₁ p = some v := by
  simp only [jointTarget, hd, hs, Option.bind_none]

theorem jointTarget_of_coll (hd : Digit.digitTweak p = none)
    (hs : (Sibling.hTweak p).bind (sibTarget (Hashes.ofTable (tableOf s₁.cache)) sk) = none) :
    jointTarget sk s₁ p = collTarget sk.S s₁ p := by
  simp only [jointTarget, hd, hs, Option.bind_none]

/-- The node of a fresh answer is the joint target of its point with probability at most
`2^-160`. -/
theorem prEvent_jointHit_le (sk : SecretKey) (s₁ : OwnedCache Owner hashSpec) (t : Point) :
    Pr{let u ← ($ᵗ hashSpec.Range t : ProbComp (hashSpec.Range t))}[JointHit sk s₁ t u] ≤
      1 / 2 ^ 160 := by
  cases h : jointTarget sk s₁ t with
  | none =>
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => ?_).le.trans zero_le
    rw [hu.2] at h
    cases h
  | some v =>
    refine (prEvent_mono _ _ (fun u => nodeTag t u = v) fun u hu => ?_).trans
      (prEvent_nodeTag_le t v)
    rw [hu.2] at h
    exact (Option.some.inj h)

/-! ## The three events are hits of the joint target -/

section Hits

variable {mode : Mode} {A : Adversary}
  {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
  {z : Transcript × OwnedCache Owner hashSpec}

/-- The content of a collision of two calls of F, H or T under a table: the forged call has the
role, the public seed and the address of the honest one, differs from it, and has the same
node. -/
theorem collision_tweaked {f : QueryImpl hashSpec Id} {c c' : Call}
    (hc : Bonsai.Collision (Hashes.ofTable f) c c') (ht : IsTweaked c) {S : Node}
    (hS : Enc.OfSeed S c) :
    IsTweaked c' ∧ Enc.OfSeed S c' ∧ Enc.tweak c = Enc.tweak c' ∧ c' ≠ c ∧
      nodeTag c'.point (f c'.point) = nodeTag c.point (f c.point) := by
  cases hc with
  | F S' A X X' ne eq => exact ⟨.inl rfl, hS, rfl, fun h => ne (by injection h), eq⟩
  | G S' A V c V' c' ne eq => simp [IsTweaked, Enc.role] at ht
  | H S' A L R L' R' ne eq =>
    exact ⟨.inr (.inl rfl), hS, rfl, fun h => ne (by injection h with _ _ hL hR; rw [hL, hR]), eq⟩
  | T S' A X X' ne eq => exact ⟨.inr (.inr rfl), hS, rfl, fun h => ne (by injection h), eq⟩

/-- **A collision of F, H or T is a hit of the joint target.** The honest call is cached at the
end of the phase before the adversary, and the forged call is a fresh sample of a non-honest
owner (R5). -/
theorem freshHit_of_collisionWin (hy : y ∈ support (directPrefix mode))
    (hz : z ∈ support (directSuffix A y)) (h : CollisionWin z) :
    FreshHit Owner.honest y.2 (JointHit y.1.2.2 y.2) z.2 := by
  have hzd := mem_support_directRun hy hz
  have hp := directPrefix_facts hy
  have hstruct := hp.settled
  rw [← sk_of_mem_support_directSuffix hz] at hstruct ⊢
  have hS : z.1.sk.S = z.1.S := (sk_S_mode_of_mem_support hzd).1
  obtain ⟨hlogsuf, hle⟩ := directSuffix_le hz
  obtain ⟨f, σ, hf, hσ, hver, honest, forged, hcoll, hpath, hforged⟩ := h
  have hfy : y.2.cache.AgreesWithFn f := agreesWithFn_of_le hle hf
  -- the honest call is cached at the end of the phase, with an honest owner
  obtain ⟨qh, hqh, hqp⟩ := path_evaluated (Hashes.ofTable f) _ _ hpath
  have htr := ((natural_structureAt _ _).trace_of_ofCache
    (hstruct (positionJ (messageDigest (Hashes.ofTable f) σ.R z.1.sk.publicKey z.1.M).run))
    hfy).2
  have hyc : (y.2.cache honest.point).isSome = true := by
    rw [← hqp, htr qh (mem_trace.mp hqh)]
    rfl
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hyc
  obtain ⟨o₁, ho₁⟩ := hp.covered _ hyc
  have hoh₁ : o₁.honest = true := hp.honest _ ho₁
  have hmem₁ : (o₁, honest.point) ∈ z.2.log := hlogsuf.subset ho₁
  -- the forged call is cached at the end of the run
  have hcached := cached_of_verify_evaluated hzd hf hσ
    (forged_evaluated (Hashes.ofTable f) z.1.sk.publicKey z.1.M σ hver hforged)
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp hcached
  have hSh : Enc.OfSeed z.1.sk.S honest := hpath.ofSeed
  obtain ⟨ht', hS', htw, hne, htag⟩ := collision_tweaked hcoll hpath.isTweaked hSh
  rw [hfy hu, hf hu'] at htag
  have htwh := callTweak_of_isTweaked hSh hpath.isTweaked
  have htwf := callTweak_of_isTweaked hS' ht'
  have hsomef : (callTweak z.1.sk.S forged.point).isSome = true := by
    rw [htwf.1]
    exact htwf.2
  have hU := honestUnique_instrumented hzd
  rw [← hS] at hU
  have hsame : ∀ e ∈ y.2.log, callTweak z.1.sk.S e.2 = callTweak z.1.sk.S honest.point →
      e.2 = honest.point := fun e he htwe =>
    hU e (hlogsuf.subset he) _ hmem₁ (hp.honest _ he) hoh₁
      (by rw [htwe, htwh.1]; exact htwh.2) htwe
  obtain ⟨o, ho, hfresh⟩ := logged_after_prefix hy hz hcached
  cases hoh : o.honest with
  | true =>
    exfalso
    have hpt := hU _ hmem₁ _ ho hoh₁ hoh (by rw [htwh.1]; exact htwh.2)
      (by rw [htwh.1, htwf.1, htw])
    exact hne (Enc.point_injOn_ofSeed _ hS' hSh hpt.symm)
  | false =>
    refine ⟨(o, forged.point), ho, hoh, hfresh hoh, u', hu', not_msg_of_callTweak hsomef, ?_⟩
    -- no derived sibling has the address of the forged call
    have hsib : (Sibling.hTweak forged.point).bind
        (sibTarget (Hashes.ofTable (tableOf y.2.cache)) z.1.sk) = none := by
      cases hh : Sibling.hTweak forged.point with
      | none => rfl
      | some w =>
        obtain ⟨i, L, R, hpi, hdec⟩ := decode_of_hTweak (S := z.1.sk.S) hh
        have hdf := Enc.decode_point z.1.sk.S forged (Enc.decodable_of_ofSeed hS')
        rw [hpi, hdec] at hdf
        obtain rfl := Option.some.inj hdf
        change sibTarget _ _ w = none
        unfold sibTarget
        refine ite_eq_right ?_
        rintro ⟨p, h, hb, hh', hw⟩
        cases honest with
        | H S₀ A₀ L₀ R₀ =>
          simp only [Enc.tweak, Enc.address, Enc.role, Option.map_some, Option.some.injEq,
            Prod.mk.injEq, true_and] at htw
          have hS₀ : S₀ = z.1.sk.S := hSh
          refine Sibling.ne_siblingCall_of_honest hzd hmem₁ hoh₁ p L₀ R₀ hb hh' ?_
          rw [hS₀, htw, hw]
        | _ => simp [Enc.tweak, Enc.address, Enc.role] at htw
    rw [jointTarget_of_coll (digitTweak_of_callTweak hsomef) hsib]
    -- the collision target is the node of the honest call
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp htwh.2
    have htwf' : callTweak z.1.sk.S forged.point = some w := by rw [htwf.1, ← htw, hw]
    have htwh' : callTweak z.1.sk.S honest.point = some w := by rw [htwh.1, hw]
    unfold collTarget
    rw [htwf', Option.bind_some]
    cases hfind : y.2.log.find? fun e => decide (callTweak z.1.sk.S e.2 = some w) with
    | none =>
      have := List.find?_eq_none.mp hfind _ ho₁
      simp [htwh'] at this
    | some e =>
      have he := List.mem_of_find?_eq_some hfind
      have hpe : callTweak z.1.sk.S e.2 = some w := by simpa using List.find?_some hfind
      obtain ⟨oe, pe⟩ := e
      obtain rfl : pe = honest.point := hsame _ he (hpe.trans htwh'.symm)
      simp only [Option.bind_some, hu, Option.map_some]
      exact congrArg some htag.symm

/-- **The preimage of a derived sibling, with its point.** In a run of the direct finish, split at
the end of the phase before the adversary: if the adversary wins by the preimage of a derived
sibling, then the point of a call of H at the address of a derived sibling was sampled after the
phase by a query with a non-honest owner, and its answer is the value of the sibling that the
cache at the end of the phase gives. This is `ROM.Sibling.targetHit_of_residualWin` with the
address of the point stated. -/
theorem siblingHit_of_residualWin (hy : y ∈ support (directPrefix mode))
    (hz : z ∈ support (directSuffix A y)) (hres : ResidualWin .siblingPreimage z) :
    ∃ (p : Position) (h : ℕ) (L R : Node) (o : Owner),
      builtHeight z.1.sk.mode p.layer ≤ h ∧ h < height p.layer ∧
      (o, (Call.H z.1.sk.S (p.treeNode h 1) L R).point) ∈ z.2.log ∧ o.honest = false ∧
      y.2.cache (Call.H z.1.sk.S (p.treeNode h 1) L R).point = none ∧
      ∃ u, z.2.cache (Call.H z.1.sk.S (p.treeNode h 1) L R).point = some u ∧
        Sibling.siblingTarget (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
          (z.1.sk.S, p.treeNode h 1) = some u := by
  have hzd := mem_support_directRun hy hz
  have hstruct := (directPrefix_facts hy).settled
  rw [← sk_of_mem_support_directSuffix hz] at hstruct
  have hf := tableOf_agrees z.2.cache
  have hf₁ := tableOf_agrees y.2.cache
  have hf' : y.2.cache.AgreesWithFn (tableOf z.2.cache) :=
    agreesWithFn_of_le (directSuffix_le hz).2 hf
  obtain ⟨hwin, σ, hσ, hev⟩ := hres
  have hver := verifySignature_of_wins hzd hwin hf hσ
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
    obtain ⟨v, hv⟩ := derivedSibling_of_structureAt (hstruct J) ℓ (h := j + 1)
      (by rw [pathPos_layer] at hb; exact hb) below
    have hvf : (derivedSibling (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S z.1.sk.skPrf
        (pathPos J ℓ) (j + 1)).run = v :=
      (natural_derivedSibling _ _ _ _).ofTable_of_ofCache hv hf'
    have hvf₁ : (derivedSibling (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.S z.1.sk.skPrf
        (pathPos J ℓ) (j + 1)).run = v :=
      (natural_derivedSibling _ _ _ _).ofTable_of_ofCache hv hf₁
    have htgt : Sibling.siblingTarget (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (z.1.sk.S, (pathPos J ℓ).treeNode (j + 1) 1) = some v := by
      rw [Sibling.siblingTarget, ite_eq_left rfl]
      exact congrArg some hvf₁
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hcached
    obtain rfl : u = v := (hf hu).symm.trans (Eq.trans preimage hvf)
    obtain ⟨o, ho, hfresh⟩ := logged_after_prefix hy hz hcached
    cases hoh : o.honest with
    | false => exact ⟨pathPos J ℓ, j + 1, L, R, o, hb, hh, ho, hoh, hfresh hoh, u, hu, htgt⟩
    | true =>
      exact absurd rfl (Sibling.ne_siblingCall_of_honest hzd ho hoh (pathPos J ℓ) L R hb hh)

/-- **The three events are hits of the joint target.** In a run of the direct finish, split at
the end of the phase before the adversary into the state `y.2` and the rest: if the adversary's
output shows a collision of F, H or T, a digit-hash collision or the preimage of a derived
sibling, then a point sampled after `y.2` by a query with a non-honest owner, which is no
message-dependent point, has the joint target of `y.2` as the node of its answer. -/
theorem freshHit_of_targetWin (hy : y ∈ support (directPrefix mode))
    (hz : z ∈ support (directSuffix A y))
    (h : CollisionWin z ∨ ResidualWin .digitCollision z ∨ ResidualWin .siblingPreimage z) :
    FreshHit Owner.honest y.2 (JointHit y.1.2.2 y.2) z.2 := by
  rcases h with h | h | h
  · exact freshHit_of_collisionWin hy hz h
  · obtain ⟨e, he, hn, hnone, u, hu, w, hw, ht⟩ := Digit.targetHit_of_residualWin hy hz h
    exact ⟨e, he, hn, hnone, u, hu, not_msg_of_digitTweak hw,
      jointTarget_of_digit (by rw [hw]; exact ht)⟩
  · obtain ⟨p, h', L, R, o, hb, hh, ho, hoh, hnone, u, hu, htgt⟩ :=
      siblingHit_of_residualWin hy hz h
    rw [← sk_of_mem_support_directSuffix hz]
    have htw := Sibling.hTweak_point z.1.sk.S (p.treeNode h' 1) L R
    refine ⟨(o, _), ho, hoh, hnone, u, hu, not_msg_of_hTweak htw,
      jointTarget_of_sibling (digitTweak_of_hTweak htw) ?_⟩
    rw [htw]
    change sibTarget _ _ _ = _
    rw [sibTarget, ite_eq_left ⟨p, h', hb, hh, rfl⟩]
    exact htgt

end Hits

/-! ## The guessed randomizers of a custody key -/

section Guess

variable {A : Adversary} {q qs : ℕ}
  {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
  {z : Transcript × OwnedCache Owner hashSpec}

/-- At the end of the phase before the adversary no randomizer is guessed: every logged point
has an honest owner. -/
theorem not_guess_prefix {mode : Mode} (hy : y ∈ support (directPrefix mode)) (S : Node) :
    ¬ PairHit (Coverage.linkG S) (Coverage.hitG S) y.2 := by
  refine not_pairHit_of_pairCount_eq_zero (Nat.le_zero.mp ?_)
  refine (pairCount_le_mul (fun e => Owner.honest e.1) (fun e => !Owner.honest e.1)
    (fun e e' h => ⟨(Coverage.linkG_spec h).1, by simp [(Coverage.linkG_spec h).2.1]⟩)
    y.2.log).trans (le_of_eq ?_)
  have h0 : y.2.log.countP (fun e => !Owner.honest e.1) = 0 := (directPrefix_facts hy).count
  rw [h0, Nat.mul_zero]

/-- **One budget for the targets and the guessed randomizers.** In a run of the direct finish of
a custody key for an adversary of cost at most `q`, split at the end of the phase before the
adversary: the fresh samples of non-honest owners at points that are not message-dependent, and
the pairs of a randomizer point and an older point of the first digest stage, are together at
most `q`. Every query of the adversary to the first digest stage is paired with at most one
randomizer point. -/
theorem count_le (hA : A.QueryBound q qs) (hy : y ∈ support (directPrefix .custody))
    (hz : z ∈ support (directSuffix A y)) :
    freshClassCount Owner.honest (fun t => !isMsgPoint y.1.2.2.S t) y.2 z.2 +
      pairCount (Coverage.linkG y.1.2.2.S) z.2.log ≤ q := by
  have hzd := mem_support_directRun hy hz
  obtain ⟨hs, hinv, hF⟩ := Coverage.run_facts hzd
  rw [sk_of_mem_support_directSuffix hz] at hinv hF
  have hq : otherCount Owner.honest z.2 ≤ q := by
    have h := otherCount_le_of_mem_support_run Owner.honest
      (isQueryBoundP_instrumented hA .custody directPre fun _ => pure ()) OwnedCache.empty hzd
    simpa [otherCount, OwnedCache.empty] using h
  have hpair : pairCount (Coverage.linkG y.1.2.2.S) z.2.log ≤
      z.2.log.countP fun e => !Owner.honest e.1 && isMsgPoint y.1.2.2.S e.2 := by
    refine pairCount_le_of_unique _ (fun e e' h => ?_) z.2.log hs.nodup_log
      fun e₁ h₁ e₂ h₂ e' hl₁ hl₂ => ?_
    · obtain ⟨-, h2, -, M, R, -, hi⟩ := Coverage.linkG_spec h
      simp [h2, isMsgPoint_of_iArgs hi]
    · obtain ⟨ho₁, -, -, M₁, R₁, hr₁, hi₁⟩ := Coverage.linkG_spec hl₁
      obtain ⟨ho₂, -, -, M₂, R₂, hr₂, hi₂⟩ := Coverage.linkG_spec hl₂
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hi₁.symm.trans hi₂))
      exact (Coverage.randPt_of_randMsg (o := e₁.1) (p := e₁.2) hinv hF h₁ ho₁ hr₁).trans
        (Coverage.randPt_of_randMsg (o := e₂.1) (p := e₂.2) hinv hF h₂ ho₂ hr₂).symm
  refine (add_le_add (freshClassCount_le Owner.honest _ y.2 z.2) hpair).trans
    ((countP_add_countP_le z.2.log _ _ (fun e => !Owner.honest e.1) (fun e _ h => ?_)
      (fun e _ h => ?_) fun e _ h h' => ?_).trans hq)
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h h'
    rw [h.2] at h'
    exact absurd h'.2 (by simp)

end Guess

end Shared

/-! ## The bounds -/

section Bounds

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- **An event bounded after the phase before the adversary.** A bound on an event that holds on
the rest of the run from every state at the end of the phase holds on the run of the direct
finish. -/
theorem prEvent_directRun_le_of_suffix {E : Transcript × OwnedCache Owner hashSpec → Prop}
    {b : ℝ≥0∞}
    (h : ∀ y ∈ support (directPrefix mode), Pr{let z ← directSuffix A y}[E z] ≤ b) :
    Pr{let z ← directRun mode A}[E z] ≤ b := by
  rw [directRun_eq_prefix_bind]
  exact prEvent_bind_le_of_forall_le_of_support _ _ _ h

/-- **The three classes of target hits, on one budget.** For an adversary of cost at most `q`, in
the run of the direct finish of either key mode: the probability that the adversary's output
shows a collision of F, H or T, a digit-hash collision or the preimage of a derived sibling is at
most `q / 2^160`. Each query of the adversary or of the final verification is charged once: its
point has at most one target. -/
theorem prEvent_targetWin_le (hA : A.QueryBound q qs) :
    Pr{let z ← directRun mode A}[
        CollisionWin z ∨ ResidualWin .digitCollision z ∨ ResidualWin .siblingPreimage z] ≤
      q / 2 ^ 160 := by
  refine prEvent_directRun_le_of_suffix fun y hy => ?_
  have h := prEvent_freshHit_le (honest := Owner.honest) (hit := Shared.JointHit y.1.2.2 y.2)
    (ε := 1 / 2 ^ 160) (Shared.prEvent_jointHit_le _ _)
    (instrumentedSuffix A (fun _ => pure ()) y.1) (isQueryBoundP_instrumentedSuffix hA _ _)
    (directPrefix_facts hy).logged
  rw [mul_one_div] at h
  exact (prEvent_mono_of_support _ _ _ fun z hz hE => Shared.freshHit_of_targetWin hy hz hE).trans h

/-- **The target hits and the guessed randomizers of a custody key, on one budget.** For an
adversary of cost at most `q`, in the run of the direct finish of a custody key: the probability
that the adversary's output shows a collision of F, H or T, a digit-hash collision or the
preimage of a derived sibling, or that a randomizer is guessed (the signing oracle samples the
randomizer of a message, and a query of the adversary to the first digest stage for that message
and that randomizer is older), is at most `q / 2^160`. A query to the first digest stage is
charged for the randomizer of its message, and every other query for the target of its point. -/
theorem prEvent_targetWin_or_guess_le (hA : A.QueryBound q qs) :
    Pr{let z ← directRun .custody A}[
        (CollisionWin z ∨ ResidualWin .digitCollision z ∨ ResidualWin .siblingPreimage z) ∨
          PairHit (Coverage.linkG z.1.S) (Coverage.hitG z.1.S) z.2] ≤ q / 2 ^ 160 := by
  refine prEvent_directRun_le_of_suffix fun y hy => ?_
  have hp := directPrefix_facts hy
  have h := prEvent_freshHit_or_pairHit_le (honest := Owner.honest)
    (cls := fun t => !isMsgPoint y.1.2.2.S t) (hitF := Shared.JointHit y.1.2.2 y.2)
    (link := Coverage.linkG y.1.2.2.S) (hitP := Coverage.hitG y.1.2.2.S) (ε := 1 / 2 ^ 160)
    (Shared.prEvent_jointHit_le _ _) (fun t u h => by simp [h.1]) (Coverage.hitG_le _)
    (instrumentedSuffix A (fun _ => pure ()) y.1) hp.logged (Shared.not_guess_prefix hy _)
    (N := q) fun z hz => Shared.count_le hA hy hz
  rw [mul_one_div] at h
  refine (prEvent_mono_of_support _ _ _ fun z hz hE => ?_).trans h
  have hS : z.1.S = y.1.2.2.S := by
    obtain ⟨-, -, -, hS, -⟩ := directSuffix_run hz
    rw [hS, hp.S_mode.1]
  rw [hS] at hE
  exact hE.imp (Shared.freshHit_of_targetWin hy hz) id

end Bounds

end ROM
