import ROM.CoverageSide
import ROM.CoverageLemma
import ROM.CoverageIdeal
import ROM.HiddenQueries
import Bonsai.DigestUniform
import Roadmap.Attr

/-!
# FORS coverage in the adaptive game, custody keys (B3)

The bound on `ROM.CoveredWin` in the run of the direct finish of a custody key: the statement
`ROM.CoverageBound .custody` of `ROM/SecretsSplit.lean` with an explicit bound.

Plan: `fv/plans/proof-coverage.md` (B3 with PROB5 and NUM2); `fv/plans/proof-direct.md` (hop
G2 → G3; statements still to prove); `fv/plans/roadblocks.md` (RB-B3).

**Headline** (`coverageBound_custody`). For an adversary of cost at most `q` with at most
`qs ≤ 2^28` signing queries, the probability that it wins the run of the direct finish of a
custody key with a covered digest is at most

  `q / 2^163 + (q / 2^160 + q / 2^320) + q / 2^160 + q · qs / 2^512 + (q + qs)² / 2^513`.

**The five events.** A win with a covered digest shows one of five events
(`events_of_coveredWin`); the declarations are in the namespace `ROM.Coverage`.

1. *SK.prf is queried*: a hash query of the adversary or of the final verification is keyed by
   SK.prf. Bound `q / 2^160 + q / 2^320` (`ROM.prEvent_prfQueried_le`, hop G1 → G2).
2. *A randomizer is guessed* (`linkG`, `hitG`): the signing oracle samples the randomizer of a
   message `M`, and a query of the adversary to the first digest stage, for `M` and with that
   randomizer, is older. Bound `q / 2^160`: each query of the adversary is paired with the one
   randomizer point of its message.
3. *A first-stage digest is guessed* (`linkP`, `hitP`): the signing oracle samples a first-stage
   digest, and a query of the adversary to the digest D with that first-stage input is older.
   Bound `q · qs / 2^512`.
4. *Two first-stage digests collide* (`linkC`, `hitC`). Bound `(q + qs)² / 2^513` (PROB5).
5. *A digest of the adversary is covered* (`CovHit`): the digest at a point that the adversary or
   the final verification sampled is covered by the digests at the points that the signing oracle
   sampled, of which there are at most `qs`. Bound `q / 2^163`: the generic lemma
   `ROM.prEvent_coveredHit_le` with the ideal average of NUM2 (`avgCov_digestDraw_le`,
   `Bonsai.prEvent_digestSig_eq`).

Without the events 1 to 4, the digest point of every answered signing query was sampled by the
signing oracle (`signer_digest_honest`), and the digest point of the adversary's output was not
(`forged_digest_other`): its message was never signed, so its first-stage point is not a point
of the signing oracle, and a digest point of the signing oracle with its first-stage digest would
be a collision of the first stage. The events 2 to 4 are instances of
`ROM.prEvent_pairHit_le`.

All values of the event are read at cached points: the digest points of the answered signing
queries and of the adversary's output are evaluated in the run.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai Numerics.Num2 Bonsai.Coverage

namespace Coverage

attribute [local irreducible] allPositions

/-! ## Classes of points and tags of answers -/

/-- A point with a 64-byte answer: every point except those of BLAKE2s. -/
def is64 : Point → Bool
  | .blake2s _ => false
  | _ => true

/-- The answer at a point as 64 bytes; zeros at a point of BLAKE2s. -/
def asDigest : (p : Point) → p.Out → Vector UInt8 64
  | .blake2s _, _ => Vector.replicate 64 0
  | .blake2b _, u => u
  | .blake2bKey40 _ _, u => u
  | .blake2bKey20 _ _, u => u

/-- The points with a 64-byte answer that decode, relative to the public seed `S`, to a call of
the role `r`. -/
def isRole (S : Node) (r : Enc.Role) (p : Point) : Bool := is64 p && pointRole S p == some r

/-- The position and FORS indices of the answer at a point. -/
def digestTag (p : Point) (u : p.Out) : Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight) :=
  digestSig (asDigest p u)

/-- The message of the randomizer call that a point decodes to. -/
def randMsg (S : Node) (p : Point) : Option Bytes :=
  match Enc.decode S p with
  | some (.randomizer _ _ M _) => some M
  | _ => none

/-- The randomizer and the message of the first-stage call that a point decodes to. -/
def iArgs (S : Node) (p : Point) : Option (Node × Bytes) :=
  match Enc.decode S p with
  | some (.I R _ M) => some (R, M)
  | _ => none

/-- The first-stage input of the digest call that a point decodes to. -/
def dArg (S : Node) (p : Point) : Option (Vector UInt8 64) :=
  match Enc.decode S p with
  | some (.D _ _ x) => some x
  | _ => none

theorem pointRole_of_isRole {S : Node} {r : Enc.Role} {p : Point} (h : isRole S r p = true) :
    pointRole S p = some r := by
  simp only [isRole, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem isMsgPoint_of_isRole {S : Node} {r : Enc.Role} {p : Point} (h : isRole S r p = true)
    (hr : isMsgRole r = true) : isMsgPoint S p = true :=
  isMsgPoint_of_role (pointRole_of_isRole h) hr

variable {sk : SecretKey}

theorem decode_randAt (M : Bytes) (c : UInt32) :
    Enc.decode sk.S (randAt sk M c) = some (.randomizer sk.skPrf sk.S M c) :=
  Enc.decode_point _ _ (Enc.decodable_of_ofSeed (c := .randomizer sk.skPrf sk.S M c) rfl)

theorem decode_iPt (R : Node) (M : Bytes) :
    Enc.decode sk.S (iPt sk R M) = some (.I R sk.publicKey M) :=
  Enc.decode_point _ _ (Enc.decodable_of_ofSeed (c := .I R sk.publicKey M) rfl)

theorem decode_dPt (R : Node) (x : Vector UInt8 64) :
    Enc.decode sk.S (dPt sk R x) = some (.D R sk.S x) :=
  Enc.decode_point _ _ (Enc.decodable_of_ofSeed (c := .D R sk.S x) rfl)

theorem isRole_iPt (R : Node) (M : Bytes) : isRole sk.S .I (iPt sk R M) = true := by
  rw [isRole, pointRole_iPt]
  rfl

theorem isRole_dPt (R : Node) (x : Vector UInt8 64) : isRole sk.S .D (dPt sk R x) = true := by
  rw [isRole, pointRole_dPt]
  rfl

theorem is64_randPt (M : Bytes) : is64 (randPt sk M) = true := rfl

theorem honest_sign : Owner.sign.honest = true := rfl

theorem randPt_eq (M : Bytes) :
    randPt sk M = Point.blake2bKey20 sk.skPrf (sk.S.toArray ++ messageLabel ++ M ++ be32 0) :=
  rfl

/-- The message of a randomizer point, read off a point with a message-dependent role. -/
theorem isMsgPoint_of_randMsg {S : Node} {p : Point} {M : Bytes} (h : randMsg S p = some M) :
    isMsgPoint S p = true := by
  unfold randMsg at h
  split at h
  · rename_i hd
    exact isMsgPoint_of_role (r := .randomizer) (by simp [pointRole, hd, Enc.role]) rfl
  · cases h

/-! ## The events -/

/-- **A digest of the adversary is covered.** In the state `s`, at most `n` digest points have an
honest owner, and the digest at some digest point with a non-honest owner is covered, in the
sense of `Numerics.Num2.Covered`, by the digests at the digest points with honest owners. -/
def CovHit (S : Node) (n : ℕ) (s : OwnedCache Owner hashSpec) : Prop :=
  histCount Owner.honest (isRole S .D) s ≤ n ∧
    ∃ a ∈ otherTags Owner.honest (isRole S .D) digestTag s,
      Covered (histTags Owner.honest (isRole S .D) digestTag s) a

/-- The pairs of the event "a randomizer is guessed": a randomizer point with an honest owner
and an older first-stage point with a non-honest owner, for the same message. -/
def linkG (S : Node) (e e' : Owner × Point) : Bool :=
  e.1.honest && !e'.1.honest && is64 e.2 &&
    match randMsg S e.2, iArgs S e'.2 with
    | some M, some (_, M') => decide (M = M')
    | _, _ => false

/-- The randomizer read off the answer at the newer point is the randomizer of the older
first-stage point. -/
def hitG (S : Node) (t : Point) (u : t.Out) (t' : Point) (_ : t'.Out) : Prop :=
  ∃ R M, iArgs S t' = some (R, M) ∧ first20 (asDigest t u) = R

/-- The pairs of the event "a first-stage digest is guessed": a first-stage point with an honest
owner and an older digest point with a non-honest owner. -/
def linkP (S : Node) (e e' : Owner × Point) : Bool :=
  e.1.honest && !e'.1.honest && isRole S .I e.2 && isRole S .D e'.2

/-- The answer at the newer point is the first-stage input of the older digest point. -/
def hitP (S : Node) (t : Point) (u : t.Out) (t' : Point) (_ : t'.Out) : Prop :=
  dArg S t' = some (asDigest t u)

/-- The pairs of the event "two first-stage digests collide": two first-stage points. -/
def linkC (S : Node) (e e' : Owner × Point) : Bool := isRole S .I e.2 && isRole S .I e'.2

/-- The answers at the two points are equal. -/
def hitC (t : Point) (u : t.Out) (t' : Point) (u' : t'.Out) : Prop :=
  asDigest t u = asDigest t' u'

/-! ## Lists -/

/-- Two different members of a list: one is after the other. -/
theorem exists_split_of_mem {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) :
    (∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ b ∈ l₂) ∨ (∃ l₁ l₂, l = l₁ ++ b :: l₂ ∧ a ∈ l₂) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem h
    exact .inr ⟨m₁, m₂ ++ a :: l₂, by simp, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · exact .inl ⟨l₁, l₂, rfl, h⟩

/-- A list without duplicates whose members are each related to a member of a second list, by a
relation that relates at most one element to each member of the second list, is at most as long
as the second list. -/
theorem length_le_of_rel {α β : Type} {l : List α} {m : List β} (R : α → β → Prop)
    (hl : l.Nodup) (h : ∀ a ∈ l, ∃ b ∈ m, R a b) (hfun : ∀ a a' b, R a b → R a' b → a = a') :
    l.length ≤ m.length := by
  classical
  let g : β → Option α := fun b => if h : ∃ a, R a b then some h.choose else none
  have hsub : l.map some ⊆ m.map g := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, hab⟩ := h a ha
    refine List.mem_map.mpr ⟨b, hb, ?_⟩
    have hex : ∃ a, R a b := ⟨a, hab⟩
    simp only [g, hex, ↓reduceDIte]
    exact congrArg some (hfun _ _ _ hex.choose_spec hab)
  have := (List.Nodup.subperm (hl.map (Option.some_injective _)) hsub).length_le
  simpa using this

/-! ## The final state of a run -/

section Final

variable {s : OwnedCache Owner hashSpec} {signed : List Bytes}

/-- A point with an honest owner and a message-dependent role, in a state that satisfies the
invariant: the randomizer point, the first-stage point or the digest point of a signed
message. -/
theorem honest_msg_point (hinv : SignInv sk signed s)
    (hF : ∀ o p, (o, p) ∈ s.log → o.honest = true → isMsgPoint sk.S p = true → o = Owner.sign)
    {o : Owner} {p : Point} (hmem : (o, p) ∈ s.log) (ho : o.honest = true)
    (hm : isMsgPoint sk.S p = true) :
    ∃ M ∈ signed, ∃ y x : Vector UInt8 64, s.cache (randPt sk M) = some y ∧
      s.cache (iPt sk (first20 y) M) = some x ∧
      (p = randPt sk M ∨ p = iPt sk (first20 y) M ∨ p = dPt sk (first20 y) x) := by
  obtain rfl := hF o p hmem ho hm
  exact hinv.prov p hmem hm

/-- The points of a role with honest owners are at most as many as the signed messages, for the
roles of the first stage and of the digest. -/
theorem countP_honest_role_le (hs : Sound s) (hinv : SignInv sk signed s)
    (hF : ∀ o p, (o, p) ∈ s.log → o.honest = true → isMsgPoint sk.S p = true → o = Owner.sign)
    {r : Enc.Role} (hr : r = .I ∨ r = .D) :
    s.log.countP (fun e => e.1.honest && isRole sk.S r e.2) ≤ signed.length := by
  rw [List.countP_eq_length_filter]
  refine length_le_of_rel (fun e M => ∃ y x : Vector UInt8 64, s.cache (randPt sk M) = some y ∧
      s.cache (iPt sk (first20 y) M) = some x ∧
      (e.2 = iPt sk (first20 y) M ∨ e.2 = dPt sk (first20 y) x) ∧ e.1 = Owner.sign ∧
      isRole sk.S r e.2 = true)
    (hs.nodup_log.filter _) (fun e he => ?_) ?_
  · obtain ⟨hmem, hp⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true] at hp
    have hm : isMsgPoint sk.S e.2 = true :=
      isMsgPoint_of_isRole hp.2 (by rcases hr with rfl | rfl <;> rfl)
    obtain ⟨M, hM, y, x, hy, hx, hcase⟩ := honest_msg_point hinv hF hmem hp.1 hm
    refine ⟨M, hM, y, x, hy, hx, ?_, hF _ _ hmem hp.1 hm, hp.2⟩
    rcases hcase with h | h | h
    · have := (pointRole_of_isRole hp.2).symm.trans
        ((congrArg (pointRole sk.S) h).trans (pointRole_randPt M))
      rcases hr with rfl | rfl <;> cases this
    · exact .inl h
    · exact .inr h
  · rintro ⟨o, p⟩ ⟨o', p'⟩ M ⟨y, x, hy, hx, hcase, ho, hrole⟩ ⟨y', x', hy', hx', hcase', ho', hrole'⟩
    obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
    obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
    dsimp only at hcase hcase' ho ho' hrole hrole'
    subst ho ho'
    have hrp := pointRole_of_isRole hrole
    have hrp' := pointRole_of_isRole hrole'
    rcases hcase with rfl | rfl <;> rcases hcase' with rfl | rfl
    · rfl
    · rw [pointRole_iPt] at hrp
      rw [pointRole_dPt] at hrp'
      cases hrp.trans hrp'.symm
    · rw [pointRole_dPt] at hrp
      rw [pointRole_iPt] at hrp'
      cases hrp.trans hrp'.symm
    · rfl

/-- **The digest point of a signed message was sampled by the signing oracle**, unless the
randomizer point has a non-honest owner, a randomizer was guessed, or a first-stage digest was
guessed. -/
theorem signer_digest_honest (hs : Sound s) (hinv : SignInv sk signed s)
    (hF : ∀ o p, (o, p) ∈ s.log → o.honest = true → isMsgPoint sk.S p = true → o = Owner.sign)
    {M : Bytes} {y x d : Vector UInt8 64} (hy : s.cache (randPt sk M) = some y)
    (hx : s.cache (iPt sk (first20 y) M) = some x)
    (hd : s.cache (dPt sk (first20 y) x) = some d) :
    (∃ o, (o, randPt sk M) ∈ s.log ∧ o.honest = false) ∨
      PairHit (linkG sk.S) (hitG sk.S) s ∨ PairHit (linkP sk.S) (hitP sk.S) s ∨
      ∃ o, (o, dPt sk (first20 y) x) ∈ s.log ∧ o.honest = true := by
  obtain ⟨oY, hY⟩ := hs.covered (randPt sk M) (by rw [hy]; rfl)
  cases hoY : oY.honest with
  | false => exact .inl ⟨oY, hY, hoY⟩
  | true =>
    obtain rfl := hF _ _ hY hoY (isMsgPoint_randPt M)
    obtain ⟨oX, hX, hXcase⟩ := hinv.yx M y hy hY
    cases hoX : oX.honest with
    | false =>
      -- the first-stage point is older and not honest: the randomizer was guessed
      obtain ⟨l₁, oa, l₂, hl, hX₂⟩ := hXcase.resolve_left (by simp [hoX])
      obtain rfl : oa = Owner.sign :=
        hs.owner_eq (hl ▸ List.mem_append_right _ List.mem_cons_self) hY
      refine .inr (.inl ⟨l₁, _, l₂, hl, _, hX₂, ?_, y, x, hy, hx, first20 y, M, ?_, rfl⟩)
      · simp [linkG, hoX, honest_sign, is64_randPt, randMsg, iArgs, decode_randAt, decode_iPt]
      · simp [iArgs, decode_iPt]
    | true =>
      obtain rfl := hF _ _ hX hoX (isMsgPoint_iPt _ M)
      obtain ⟨oD, hD, hDcase⟩ := hinv.xd (first20 y) M x hx hX
      cases hoD : oD.honest with
      | true => exact .inr (.inr (.inr ⟨oD, hD, hoD⟩))
      | false =>
        -- the digest point is older and not honest: the first-stage digest was guessed
        obtain ⟨l₁, oa, l₂, hl, hD₂⟩ := hDcase.resolve_left (by simp [hoD])
        obtain rfl : oa = Owner.sign :=
          hs.owner_eq (hl ▸ List.mem_append_right _ List.mem_cons_self) hX
        refine .inr (.inr (.inl ⟨l₁, _, l₂, hl, _, hD₂, ?_, x, d, hx, hd, ?_⟩))
        · simp [linkP, hoD, honest_sign, isRole_iPt, isRole_dPt]
        · simp [hitP, dArg, decode_dPt, asDigest, iPt, Call.point]

/-- **The digest point of the adversary's output was not sampled by the signing oracle**, unless
two first-stage digests collide: its message is not a signed message. -/
theorem forged_digest_other (hs : Sound s) (hinv : SignInv sk signed s)
    (hF : ∀ o p, (o, p) ∈ s.log → o.honest = true → isMsgPoint sk.S p = true → o = Owner.sign)
    {R : Node} {M : Bytes} (hM : M ∉ signed) {x d : Vector UInt8 64}
    (hx : s.cache (iPt sk R M) = some x) (hd : s.cache (dPt sk R x) = some d) :
    PairHit (linkC sk.S) hitC s ∨ ∃ o, (o, dPt sk R x) ∈ s.log ∧ o.honest = false := by
  obtain ⟨oD, hD⟩ := hs.covered (dPt sk R x) (by rw [hd]; rfl)
  cases hoD : oD.honest with
  | false => exact .inr ⟨oD, hD, hoD⟩
  | true =>
    left
    obtain ⟨M', hM', y', x', hy', hx', hcase⟩ :=
      honest_msg_point hinv hF hD hoD (isMsgPoint_dPt R x)
    have hRx : R = first20 y' ∧ x = x' := by
      rcases hcase with h | h | h
      · have := (pointRole_dPt (sk := sk) R x).symm.trans
          ((congrArg (pointRole sk.S) h).trans (pointRole_randPt _))
        cases this
      · have := (pointRole_dPt (sk := sk) R x).symm.trans
          ((congrArg (pointRole sk.S) h).trans (pointRole_iPt _ _))
        cases this
      · exact dPt_inj h
    obtain ⟨rfl, rfl⟩ := hRx
    -- two first-stage points with one answer
    obtain ⟨o₁, h₁⟩ := hs.covered (iPt sk (first20 y') M) (by rw [hx]; rfl)
    obtain ⟨o₂, h₂⟩ := hs.covered (iPt sk (first20 y') M') (by rw [hx']; rfl)
    have hne : (o₁, iPt sk (first20 y') M) ≠ (o₂, iPt sk (first20 y') M') := fun h =>
      hM ((iPt_inj (Prod.mk.inj h).2).2 ▸ hM')
    have hlink : ∀ a b : Owner, linkC sk.S (a, iPt sk (first20 y') M) (b, iPt sk (first20 y') M')
        = true ∧ linkC sk.S (a, iPt sk (first20 y') M') (b, iPt sk (first20 y') M) = true :=
      fun a b => by simp [linkC, isRole_iPt]
    rcases exists_split_of_mem h₁ h₂ hne with ⟨l₁, l₂, hl, hmem⟩ | ⟨l₁, l₂, hl, hmem⟩
    · exact ⟨l₁, _, l₂, hl, _, hmem, (hlink _ _).1, x, x, hx, hx', rfl⟩
    · exact ⟨l₁, _, l₂, hl, _, hmem, (hlink _ _).2, x, x, hx', hx, rfl⟩

end Final

/-! ## Counting the pairs -/

section Count

variable {s : OwnedCache Owner hashSpec} {signed : List Bytes}

theorem linkG_spec {S : Node} {e e' : Owner × Point} (h : linkG S e e' = true) :
    e.1.honest = true ∧ e'.1.honest = false ∧ is64 e.2 = true ∧
      ∃ M R, randMsg S e.2 = some M ∧ iArgs S e'.2 = some (R, M) := by
  unfold linkG at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  split at h4
  · rename_i M R M' hr hi
    obtain rfl : M = M' := by simpa using h4
    exact ⟨M, R, hr, hi⟩
  · cases h4

/-- A point with an honest owner that decodes to a randomizer call for the message `M` is the
randomizer point of `M`, sampled by the signing oracle. -/
theorem randPt_of_randMsg (hinv : SignInv sk signed s)
    (hF : ∀ o p, (o, p) ∈ s.log → o.honest = true → isMsgPoint sk.S p = true → o = Owner.sign)
    {o : Owner} {p : Point} (hmem : (o, p) ∈ s.log) (ho : o.honest = true) {M : Bytes}
    (h : randMsg sk.S p = some M) : (o, p) = (Owner.sign, randPt sk M) := by
  have hm := isMsgPoint_of_randMsg h
  obtain rfl := hF o p hmem ho hm
  obtain ⟨M', -, y, x, -, -, hcase⟩ := hinv.prov p hmem hm
  rcases hcase with rfl | rfl | rfl
  · rw [randMsg, decode_randAt] at h
    rw [Option.some.inj h]
  · simp [randMsg, decode_iPt] at h
  · simp [randMsg, decode_dPt] at h

/-- Every query to the first digest stage is paired with at most one randomizer point. -/
theorem pairCount_linkG_le (hs : Sound s) (hinv : SignInv sk signed s)
    (hF : ∀ o p, (o, p) ∈ s.log → o.honest = true → isMsgPoint sk.S p = true → o = Owner.sign) :
    pairCount (linkG sk.S) s.log ≤ otherCount Owner.honest s := by
  refine pairCount_le_of_unique (fun e => !Owner.honest e.1) (fun e e' h => ?_) s.log
    hs.nodup_log fun e₁ h₁ e₂ h₂ e' hl₁ hl₂ => ?_
  · simp [(linkG_spec h).2.1]
  · obtain ⟨ho₁, -, -, M₁, R₁, hr₁, hi₁⟩ := linkG_spec hl₁
    obtain ⟨ho₂, -, -, M₂, R₂, hr₂, hi₂⟩ := linkG_spec hl₂
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hi₁.symm.trans hi₂))
    exact (randPt_of_randMsg (o := e₁.1) (p := e₁.2) hinv hF h₁ ho₁ hr₁).trans
      (randPt_of_randMsg (o := e₂.1) (p := e₂.2) hinv hF h₂ ho₂ hr₂).symm

/-- The pairs of a first-stage point of the signing oracle and an older digest point of the
adversary. -/
theorem pairCount_linkP_le (hs : Sound s) (hinv : SignInv sk signed s)
    (hF : ∀ o p, (o, p) ∈ s.log → o.honest = true → isMsgPoint sk.S p = true → o = Owner.sign) :
    pairCount (linkP sk.S) s.log ≤ signed.length * otherCount Owner.honest s := by
  refine (pairCount_le_mul (fun e => e.1.honest && isRole sk.S .I e.2)
    (fun e => !Owner.honest e.1) (fun e e' h => ?_) s.log).trans
    (Nat.mul_le_mul_right _ (countP_honest_role_le hs hinv hF (.inl rfl)))
  simp only [linkP, Bool.and_eq_true] at h
  exact ⟨by simp [h.1.1.1, h.1.2], h.1.1.2⟩

theorem countP_le_countP_and_add {α : Type} (a p : α → Bool) (l : List α) :
    l.countP p ≤ l.countP (fun e => a e && p e) + l.countP (fun e => !a e) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.countP_cons]
    cases a e <;> cases p e <;> simp <;> omega

/-- The pairs of first-stage points. -/
theorem pairCount_linkC_le (hs : Sound s) (hinv : SignInv sk signed s)
    (hF : ∀ o p, (o, p) ∈ s.log → o.honest = true → isMsgPoint sk.S p = true → o = Owner.sign) :
    pairCount (linkC sk.S) s.log ≤ (otherCount Owner.honest s + signed.length) ^ 2 / 2 := by
  have h2 := two_mul_pairCount_le_sq (link := linkC sk.S) (fun e => isRole sk.S .I e.2)
    (fun e e' h => by simpa [linkC] using h) s.log
  have hc : s.log.countP (fun e => isRole sk.S .I e.2) ≤
      otherCount Owner.honest s + signed.length :=
    (countP_le_countP_and_add (fun e => Owner.honest e.1) _ s.log).trans
      ((add_le_add (countP_honest_role_le hs hinv hF (.inl rfl)) le_rfl).trans
        (Nat.add_comm _ _).le)
  rw [Nat.le_div_iff_mul_le (by norm_num), Nat.mul_comm]
  exact h2.trans (Nat.pow_le_pow_left hc 2)

end Count

/-! ## The run -/

section Run

variable {A : Adversary} {q qs : ℕ}

/-- In a run with a query log, every point with a non-honest owner is in the query log. -/
theorem mem_qlog_of_other {α : Type} (oa : OracleComp ownedGameSpec α)
    {z : α × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support ((simulateQ ownedQlogImpl oa).run (OwnedCache.empty, []))) :
    ∀ e ∈ z.2.1.log, e.1.honest = false → e.2 ∈ z.2.2 := by
  refine OracleComp.simulateQ_run_preservesInv ownedQlogImpl
    (fun st => ∀ e ∈ st.1.log, e.1.honest = false → e.2 ∈ st.2) (fun t st hst z hz => ?_) oa
    (OwnedCache.empty, []) (by simp [OwnedCache.empty]) z hz
  rw [ownedQlogImpl, QueryImpl.mem_support_extendState_run_iff] at hz
  obtain ⟨hz, hl⟩ := hz
  rcases t with n | ⟨o, x⟩
  · rcases step_cases _ _ hz with h | ⟨_, _, _, ht, -, -⟩
    · dsimp only at h hl
      rw [hl, h]
      exact hst
    · cases ht
  · dsimp only at hl
    rw [hl]
    rcases step_cases _ _ hz with h | ⟨o', x', u, ht, -, h⟩
    · dsimp only at h
      rw [h]
      exact fun e he ho => subset_qlogStep o x st.2 (hst e he ho)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj ht)
      dsimp only at h
      rw [h]
      intro e he ho
      rcases List.mem_cons.mp he with rfl | he
      · rw [qlogStep_of_not_honest ho]
        exact List.mem_cons_self
      · exact subset_qlogStep _ _ st.2 (hst e he ho)

/-- The digest under a table, at the digest point of the first-stage digest. -/
theorem messageDigest_ofTable (f : QueryImpl hashSpec Id) (R : Node) (M : Bytes) :
    (messageDigest (Hashes.ofTable f) R sk.publicKey M).run =
      (f (dPt sk R (f (iPt sk R M) : Vector UInt8 64)) : Vector UInt8 64) := rfl

/-- **The digest of an answered signing query is in the history**, unless SK.prf was queried, a
randomizer was guessed or a first-stage digest was guessed. In a run of the direct finish of a
custody key with a query log, the position and FORS indices of the digest of every answered
signing query are the tag of a digest point that the signing oracle sampled. -/
theorem signed_digest_mem {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directRunQ .custody A)) {D : Vector UInt8 64}
    (hD : D ∈ runDigests (z.1, z.2.1)) :
    ((∃ input, Point.blake2bKey20 z.1.sk.skPrf input ∈ z.2.2) ∨
        PairHit (linkG z.1.sk.S) (hitG z.1.sk.S) z.2.1 ∨
        PairHit (linkP z.1.sk.S) (hitP z.1.sk.S) z.2.1) ∨
      digestSig D ∈ histTags Owner.honest (isRole z.1.sk.S .D) digestTag z.2.1 := by
  have hzD := mem_support_directRun_of_directRunQ hz
  obtain ⟨hs, hinv, hF⟩ := run_facts hzD
  have hmode := (sk_S_mode_of_mem_support hzD).2
  have hf := tableOf_agrees z.2.1.cache
  have hreads := (transcriptWith_reads_cache (mem_support_run_transcriptWith hzD)).2.1
  dsimp only at hs hinv hF hmode hreads
  simp only [runDigests, signedDigests, Transcript.signedList, List.mem_filterMap,
    List.mem_map, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hD
  obtain ⟨_, ⟨e, he, rfl⟩, σe, ⟨bytes, hbytes, hdec⟩, rfl⟩ := hD
  dsimp only at hbytes ⊢
  -- the answer is the signature of the specification under the table of the final cache
  have hcached := hreads e he
  have hsig := (natural_signingOracle z.1.sk e.1).ofTable_of_ofCache hcached hf
  change (sign (Hashes.ofTable (tableOf z.2.1.cache)) z.1.sk e.1).run.map Signature.encode =
    e.2 at hsig
  rw [hbytes] at hsig
  obtain ⟨σ', hσ', henc⟩ := Option.map_eq_some_iff.mp hsig
  obtain rfl : σ' = σe := by
    rw [← henc, Bonsai.SpecLemmas.Signature.decode_encode] at hdec
    exact Option.some.inj hdec
  have hR := sign_custody_R _ z.1.sk hmode e.1 hσ'
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp hcached
  obtain ⟨y, xe, de, hy, hxe, hde⟩ := sign_cached hr
  change z.2.1.cache (randPt z.1.sk e.1) = some y at hy
  change z.2.1.cache (iPt z.1.sk (first20 y) e.1) = some xe at hxe
  change z.2.1.cache (dPt z.1.sk (first20 y) xe) = some de at hde
  have hfy : (tableOf z.2.1.cache (randPt z.1.sk e.1) : Vector UInt8 64) = y := hf hy
  have hfxe : (tableOf z.2.1.cache (iPt z.1.sk (first20 y) e.1) : Vector UInt8 64) = xe :=
    hf hxe
  have hfde : (tableOf z.2.1.cache (dPt z.1.sk (first20 y) xe) : Vector UInt8 64) = de :=
    hf hde
  rw [randomizer_ofTable, hfy] at hR
  rw [hR, messageDigest_ofTable, hfxe, hfde]
  rcases signer_digest_honest hs hinv hF hy hxe hde with ⟨o, ho, hon⟩ | h | h | ⟨o, ho, hon⟩
  · have hq := mem_qlog_of_other _ hz _ ho hon
    dsimp only at hq
    rw [randPt_eq] at hq
    exact .inl (.inl ⟨_, hq⟩)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))
  · have hm := mem_histTags (tg := digestTag) ho hon (isRole_dPt _ _) hde
    change digestSig de ∈ _ at hm
    exact .inr hm

/-- **A win with a covered digest shows one of the five events.** In a run of the direct finish
of a custody key with a query log, for an adversary with at most `qs` signing queries: if the
adversary wins with a covered digest, then a query of the adversary or of the final verification
is keyed by SK.prf, or a digest of the adversary is covered by at most `qs` digests of the
signing oracle, or a randomizer was guessed, or a first-stage digest was guessed, or two
first-stage digests collide. -/
theorem events_of_coveredWin (hA : A.QueryBound q qs)
    {z : Transcript × OwnedCache Owner hashSpec × List Point}
    (hz : z ∈ support (directRunQ .custody A)) (hwin : CoveredWin (z.1, z.2.1)) :
    (∃ input, Point.blake2bKey20 z.1.sk.skPrf input ∈ z.2.2) ∨ CovHit z.1.S qs z.2.1 ∨
      PairHit (linkG z.1.S) (hitG z.1.S) z.2.1 ∨ PairHit (linkP z.1.S) (hitP z.1.S) z.2.1 ∨
      PairHit (linkC z.1.S) hitC z.2.1 := by
  have hzD := mem_support_directRun_of_directRunQ hz
  have hsigned := fun D hD => signed_digest_mem hz (D := D) hD
  obtain ⟨hs, hinv, hF⟩ := run_facts hzD
  have hS := (sk_S_mode_of_mem_support hzD).1
  have hf := tableOf_agrees z.2.1.cache
  have hlen : z.1.signed.length ≤ qs := by
    have h := hzD
    unfold directRun at h
    exact signed_length_le_of_mem_support_instrumented hA
      (mem_support_of_mem_support_simulateQ_run (z := (z.1, z.2.1)) _ _ _ h)
  dsimp only at hs hinv hF hS
  rw [← hS]
  obtain ⟨hw, σ, hσ, -, hcov⟩ := hwin
  dsimp only at hw hσ hcov
  -- the message of the output is not a signed message
  have hM : z.1.M ∉ z.1.signed.map (·.1) := fun h => by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp h
    exact ((forgery_of_wins_instrumented hzD hw hf).2 e he).1 heq
  -- the two digest points of the output are cached
  have hlogs := ForgedTrace.runs_verifySignature (Hashes.ofTable (tableOf z.2.1.cache))
    z.1.sk.publicKey z.1.M σ
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
    (cached_of_verify_evaluated hzD hf hσ (hlogs.evaluated (Or.inl rfl)))
  have hDc := cached_of_verify_evaluated hzD hf hσ (hlogs.evaluated (Or.inr (Or.inl rfl)))
  change z.2.1.cache (iPt z.1.sk σ.R z.1.M) = some x at hx
  have hfx : (tableOf z.2.1.cache (iPt z.1.sk σ.R z.1.M) : Vector UInt8 64) = x := hf hx
  rw [I_ofTable, hfx] at hDc
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hDc
  change z.2.1.cache (dPt z.1.sk σ.R x) = some d at hd
  have hfd : (tableOf z.2.1.cache (dPt z.1.sk σ.R x) : Vector UInt8 64) = d := hf hd
  rw [messageDigest_ofTable, hfx, hfd] at hcov
  by_cases hbad : (∃ input, Point.blake2bKey20 z.1.sk.skPrf input ∈ z.2.2) ∨
      PairHit (linkG z.1.sk.S) (hitG z.1.sk.S) z.2.1 ∨
      PairHit (linkP z.1.sk.S) (hitP z.1.sk.S) z.2.1
  · rcases hbad with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  rcases forged_digest_other hs hinv hF hM hx hd with h | ⟨o, ho, hon⟩
  · exact .inr (.inr (.inr (.inr h)))
  have hm := mem_otherTags (tg := digestTag) ho hon (isRole_dPt _ _) hd
  change digestSig d ∈ _ at hm
  refine .inr (.inl ⟨?_, digestSig d, hm, fun t => ?_⟩)
  · refine (countP_honest_role_le hs hinv hF (.inr rfl)).trans ?_
    rwa [List.length_map]
  · obtain ⟨sg, hsg, h1, h2⟩ := hcov t
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hsg
    exact ⟨digestSig D, (hsigned D hD).resolve_left hbad, h1, h2⟩

end Run

/-! ## Probabilities of one fresh answer -/

section Fresh

/-- A uniform 64-byte answer takes each value with probability at most `2^-512`. -/
theorem prEvent_digest_eq_le (x : Vector UInt8 64) :
    Pr{let u ← ($ᵗ Vector UInt8 64 : ProbComp (Vector UInt8 64))}[u = x] ≤ 1 / 2 ^ 512 := by
  rw [SampleableType.prEvent_uniformSample]
  simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton]
  rw [Bonsai.card_digest, ← pow_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]

/-- The answer at a point with a 64-byte answer takes each value with probability at most
`2^-512`. -/
theorem prEvent_asDigest_eq_le {t : Point} (ht : is64 t = true) (x : Vector UInt8 64) :
    Pr{let u ← ($ᵗ t.Out : ProbComp t.Out)}[asDigest t u = x] ≤ 1 / 2 ^ 512 := by
  cases t with
  | blake2s _ => cases ht
  | blake2b _ => exact prEvent_digest_eq_le x
  | blake2bKey40 _ _ => exact prEvent_digest_eq_le x
  | blake2bKey20 _ _ => exact prEvent_digest_eq_le x

/-- The first 20 bytes of the answer at a point with a 64-byte answer take each value with
probability at most `2^-160`. -/
theorem prEvent_first20_asDigest_le {t : Point} (ht : is64 t = true) (R : Node) :
    Pr{let u ← ($ᵗ t.Out : ProbComp t.Out)}[first20 (asDigest t u) = R] ≤ 1 / 2 ^ 160 := by
  cases t with
  | blake2s _ => cases ht
  | blake2b _ => exact prEvent_first20_le R
  | blake2bKey40 _ _ => exact prEvent_first20_le R
  | blake2bKey20 _ _ => exact prEvent_first20_le R

theorem hitG_le (S : Node) (e e' : Owner × Point) (h : linkG S e e' = true) (u' : e'.2.Out) :
    Pr{let u ← ($ᵗ e.2.Out : ProbComp e.2.Out)}[hitG S e.2 u e'.2 u'] ≤ 1 / 2 ^ 160 := by
  obtain ⟨-, -, h64, M, R, -, hi⟩ := linkG_spec h
  refine (prEvent_mono _ _ (fun u => first20 (asDigest e.2 u) = R) fun u hu => ?_).trans
    (prEvent_first20_asDigest_le h64 R)
  obtain ⟨R', M', hi', hR⟩ := hu
  rw [hi] at hi'
  rw [← (Prod.mk.inj (Option.some.inj hi')).1] at hR
  exact hR

/-- A fresh first-stage digest is the first-stage input of a given point with probability at most
`2^-512`. -/
theorem hitP_le_of_role (S : Node) {t : Point} (hI : isRole S .I t = true) (t' : Point)
    (u' : t'.Out) :
    Pr{let u ← ($ᵗ t.Out : ProbComp t.Out)}[hitP S t u t' u'] ≤ 1 / 2 ^ 512 := by
  have h64 : is64 t = true := by
    simp only [isRole, Bool.and_eq_true] at hI
    exact hI.1
  cases hd : dArg S t' with
  | none =>
    refine (prEvent_mono _ _ (fun _ => False) fun u hu => ?_).trans (by simp)
    simp [hitP, hd] at hu
  | some x =>
    refine (prEvent_mono _ _ (fun u => asDigest t u = x) fun u hu => ?_).trans
      (prEvent_asDigest_eq_le h64 x)
    rw [hitP, hd] at hu
    exact (Option.some.inj hu).symm

theorem hitP_le (S : Node) (e e' : Owner × Point) (h : linkP S e e' = true) (u' : e'.2.Out) :
    Pr{let u ← ($ᵗ e.2.Out : ProbComp e.2.Out)}[hitP S e.2 u e'.2 u'] ≤ 1 / 2 ^ 512 := by
  simp only [linkP, Bool.and_eq_true] at h
  exact hitP_le_of_role S h.1.2 _ u'

theorem hitC_le (S : Node) (e e' : Owner × Point) (h : linkC S e e' = true) (u' : e'.2.Out) :
    Pr{let u ← ($ᵗ e.2.Out : ProbComp e.2.Out)}[hitC e.2 u e'.2 u'] ≤ 1 / 2 ^ 512 := by
  simp only [linkC, Bool.and_eq_true] at h
  have h64 : is64 e.2 = true := by
    have := h.1
    simp only [isRole, Bool.and_eq_true] at this
    exact this.1
  exact prEvent_asDigest_eq_le h64 _

/-- The tag of a fresh answer at a digest point has the law of the position and FORS indices of
a uniform digest. -/
theorem digestTag_law (S : Node) (x : Point) (hx : isRole S .D x = true)
    (a : Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) :
    Pr{let u ← ($ᵗ x.Out : ProbComp x.Out)}[digestTag x u = a] =
      Pr{let b ← digestDraw}[b = a] := by
  have h64 : is64 x = true := by
    simp only [isRole, Bool.and_eq_true] at hx
    exact hx.1
  rw [digestDraw, prEvent_map]
  cases x with
  | blake2s _ => cases h64
  | blake2b _ => rfl
  | blake2bKey40 _ _ => rfl
  | blake2bKey20 _ _ => rfl

theorem covered_cons (h : List (Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)))
    (b a : Sig (Fin (2 ^ 32)) 18 (2 ^ forsHeight)) (hc : Covered h a) : Covered (b :: h) a :=
  fun t => let ⟨sg, hsg, h1⟩ := hc t; ⟨sg, List.mem_cons_of_mem _ hsg, h1⟩

/-- Half of a natural number times `2^-512` is at most the number times `2^-513`. -/
theorem natCast_half_mul_le (n : ℕ) :
    ((n / 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) ≤ (n : ℝ≥0∞) / 2 ^ 513 := by
  have h2 : ((n / 2 : ℕ) : ℝ≥0∞) ≤ (n : ℝ≥0∞) / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast Nat.div_mul_le_self n 2
  calc ((n / 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) = ((n / 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 := mul_one_div _ _
    _ ≤ (n : ℝ≥0∞) / 2 / 2 ^ 512 := ENNReal.div_le_div_right h2 _
    _ = (n : ℝ≥0∞) / 2 ^ 513 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
        ← ENNReal.mul_inv (by simp) (by simp), ← pow_succ']

end Fresh

/-! ## The bound -/

section Bound

variable {A : Adversary} {q qs : ℕ}

/-- **The facts of every run.** For an adversary of cost at most `q` with at most `qs` signing
queries, after the sampling of `K` and `S`, every run ends in a sound state with the invariant of
the signing oracle, in which every message-dependent point of an honest owner belongs to the
signing oracle, the public seed is `S`, at most `qs` messages are signed and at most `q` entries
have non-honest owners. -/
theorem body_facts (hA : A.QueryBound q qs) (K : Vector UInt8 40) (S : Node) :
    ∀ z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (directBody .custody A K S)).run OwnedCache.empty),
      Sound z.2 ∧ SignInv z.1.sk (z.1.signed.map (·.1)) z.2 ∧
        (∀ o p, (o, p) ∈ z.2.log → o.honest = true → isMsgPoint z.1.sk.S p = true →
          o = Owner.sign) ∧
        z.1.sk.S = S ∧ (z.1.signed.map (·.1)).length ≤ qs ∧ otherCount Owner.honest z.2 ≤ q := by
  have hq := isQueryBoundP_instrumentedBody hA .custody directPre (fun _ => pure ()) K S
  intro z hz
  obtain ⟨hzD, hS⟩ := mem_support_run_instrumented_of_body hz
  obtain ⟨hs, hinv, hF⟩ := run_facts (A := A) hzD
  refine ⟨hs, hinv, hF, (sk_S_mode_of_mem_support hzD).1.trans hS, ?_, ?_⟩
  · rw [List.length_map]
    exact signed_length_le_of_mem_support_instrumented hA
      (mem_support_of_mem_support_simulateQ_run _ _ _ hzD)
  · simpa [otherCount, OwnedCache.empty] using
      otherCount_le_of_mem_support_run Owner.honest hq OwnedCache.empty hz

/-- **The three events on the final state other than a guessed randomizer.** For an adversary of
cost at most `q` with at most `qs ≤ 2^28` signing queries, after the sampling of `K` and `S`: the
probability that a digest of the adversary is covered by at most `qs` digests of the signing
oracle, or a first-stage digest was guessed, or two first-stage digests collide. -/
theorem prEvent_body_rest_le (hA : A.QueryBound q qs) (hqs : qs ≤ 2 ^ 28)
    (K : Vector UInt8 40) (S : Node) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (directBody .custody A K S)).run OwnedCache.empty}[
        CovHit S qs z.2 ∨ PairHit (linkP S) (hitP S) z.2 ∨ PairHit (linkC S) hitC z.2] ≤
      q / 2 ^ 163 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513) := by
  have hq := isQueryBoundP_instrumentedBody hA .custody directPre (fun _ => pure ()) K S
  have hfacts := body_facts hA K S
  -- a digest of the adversary is covered
  have h1 := prEvent_coveredHit_le (honest := Owner.honest) (cls := isRole S .D)
    (tg := digestTag) (draw := digestDraw) (covered := Covered) covered_cons
    (digestTag_law S) _ hq qs
  have h1' : (q : ℝ≥0∞) * avgCov digestDraw Covered qs [] ≤ q / 2 ^ 163 :=
    (mul_le_mul_right (avgCov_digestDraw_le Bonsai.prEvent_digestSig_eq hqs) _).trans
      (mul_one_div _ _).le
  -- a first-stage digest is guessed
  have h3 := prEvent_pairHit_le (link := linkP S) (hit := hitP S) (ε := 1 / 2 ^ 512)
    (hitP_le S) _ (N := qs * q) fun z hz => by
      obtain ⟨hs, hinv, hF, rfl, hlen, hq'⟩ := hfacts z hz
      exact (pairCount_linkP_le hs hinv hF).trans (Nat.mul_le_mul hlen hq')
  rw [mul_one_div] at h3
  -- two first-stage digests collide
  have h4 := prEvent_pairHit_le (link := linkC S) (hit := hitC) (ε := 1 / 2 ^ 512)
    (hitC_le S) _ (N := (q + qs) ^ 2 / 2) fun z hz => by
      obtain ⟨hs, hinv, hF, rfl, hlen, hq'⟩ := hfacts z hz
      exact (pairCount_linkC_le hs hinv hF).trans
        (Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.add_le_add hq' hlen) 2))
  have h4' := h4.trans (natCast_half_mul_le _)
  refine (prEvent_or_le _ _ _).trans (add_le_add (h1.trans h1') ?_)
  exact (prEvent_or_le _ _ _).trans (add_le_add h3 h4')

/-- **The four events on the final state.** For an adversary of cost at most `q` with at most
`qs ≤ 2^28` signing queries, after the sampling of `K` and `S`: the probability that a digest of
the adversary is covered by at most `qs` digests of the signing oracle, or a randomizer was
guessed, or a first-stage digest was guessed, or two first-stage digests collide. -/
theorem prEvent_body_events_le (hA : A.QueryBound q qs) (hqs : qs ≤ 2 ^ 28)
    (K : Vector UInt8 40) (S : Node) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (directBody .custody A K S)).run OwnedCache.empty}[
        CovHit S qs z.2 ∨ PairHit (linkG S) (hitG S) z.2 ∨ PairHit (linkP S) (hitP S) z.2 ∨
          PairHit (linkC S) hitC z.2] ≤
      q / 2 ^ 163 + (q / 2 ^ 160 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513)) := by
  -- a randomizer is guessed
  have h2 := prEvent_pairHit_le (link := linkG S) (hit := hitG S) (ε := 1 / 2 ^ 160)
    (hitG_le S) _ (N := q) fun z hz => by
      obtain ⟨hs, hinv, hF, rfl, -, hq'⟩ := body_facts hA K S z hz
      exact (pairCount_linkG_le hs hinv hF).trans hq'
  rw [mul_one_div] at h2
  -- the other three events
  have hsum := (prEvent_or_le _ _ _).trans (add_le_add h2 (prEvent_body_rest_le hA hqs K S))
  rw [add_left_comm]
  refine (prEvent_mono _ _ _ fun z h => ?_).trans hsum
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

/-- The bound of FORS coverage for custody keys: the covered digests of the adversary, the query
keyed by SK.prf, the guessed randomizers, the guessed first-stage digests and the collisions of
the first digest stage. -/
noncomputable def custodyCoverBound (q qs : ℕ) : ℝ≥0∞ :=
  q / 2 ^ 163 + (q / 2 ^ 160 + q / 2 ^ 320) + q / 2 ^ 160 + (q * qs : ℕ) / 2 ^ 512 +
    ((q + qs) ^ 2 : ℕ) / 2 ^ 513

/-- The bound of FORS coverage for custody keys as a multiple of `q / 2^160` and a lower-order
term: the constant is `17/8`, from the covered digests (`1/8`), the query keyed by SK.prf (`1`)
and the guessed randomizers (`1`). -/
theorem custodyCoverBound_eq (q qs : ℕ) :
    custodyCoverBound q qs = 17 / 8 * q / 2 ^ 160 +
      (q / 2 ^ 320 + ((q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513)) := by
  have h8 : (8 : ℝ≥0∞) * 8⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have h163 : ((2 : ℝ≥0∞) ^ 163)⁻¹ = (2 ^ 160)⁻¹ * 8⁻¹ := by
    have hp : (2 : ℝ≥0∞) ^ 163 = 2 ^ 160 * 8 := by
      rw [show (163 : ℕ) = 160 + 3 from rfl, pow_add]
      congr 1
      norm_num
    rw [hp, ENNReal.mul_inv (by simp) (by simp)]
  have h17 : (17 : ℝ≥0∞) * 8⁻¹ = 8⁻¹ + 1 + 1 := by
    rw [← h8]
    ring
  simp only [custodyCoverBound, div_eq_mul_inv, h163]
  rw [h17]
  ring

end Bound

end Coverage

open Coverage in
/-- **FORS coverage in the adaptive game, custody keys (B3).** For every adversary of cost at
most `q` with at most `qs ≤ 2^28` signing queries, the probability that it wins the run of the
direct finish of a custody key with a covered digest is at most
`q / 2^163 + (q / 2^160 + q / 2^320) + q / 2^160 + q · qs / 2^512 + (q + qs)² / 2^513`. -/
@[roadmap "B3"]
theorem coverageBound_custody : CoverageBound .custody Coverage.custodyCoverBound := by
  intro A q qs hs hA
  have hqs : qs ≤ 2 ^ 28 := hs.budget
  rw [prEvent_directRun_eq]
  -- the four events of the final state, after the sampling of `K` and `S`
  have hbody : Pr{let z ← directRun .custody A}[
      CovHit z.1.S qs z.2 ∨ PairHit (linkG z.1.S) (hitG z.1.S) z.2 ∨
        PairHit (linkP z.1.S) (hitP z.1.S) z.2 ∨ PairHit (linkC z.1.S) hitC z.2] ≤
      q / 2 ^ 163 + (q / 2 ^ 160 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513)) :=
    prEvent_directRun_le_of_body
      (P := fun S z => CovHit S qs z.2 ∨ PairHit (linkG S) (hitG S) z.2 ∨
        PairHit (linkP S) (hitP S) z.2 ∨ PairHit (linkC S) hitC z.2)
      fun K S => prEvent_body_events_le hA hqs K S
  rw [prEvent_directRun_eq] at hbody
  calc Pr{let z ← directRunQ .custody A}[CoveredWin (z.1, z.2.1)]
      ≤ Pr{let z ← directRunQ .custody A}[
          (∃ input, Point.blake2bKey20 z.1.sk.skPrf input ∈ z.2.2) ∨
          (CovHit z.1.S qs z.2.1 ∨ PairHit (linkG z.1.S) (hitG z.1.S) z.2.1 ∨
            PairHit (linkP z.1.S) (hitP z.1.S) z.2.1 ∨ PairHit (linkC z.1.S) hitC z.2.1)] :=
        prEvent_mono_of_support _ _ _ fun z hz h => events_of_coveredWin hA hz h
    _ ≤ (q / 2 ^ 160 + q / 2 ^ 320) +
          (q / 2 ^ 163 + (q / 2 ^ 160 + ((qs * q : ℕ) / 2 ^ 512 +
            ((q + qs) ^ 2 : ℕ) / 2 ^ 513))) :=
        (prEvent_or_le _ _ _).trans (add_le_add (prEvent_prfQueried_le hA .custody) hbody)
    _ = Coverage.custodyCoverBound q qs := by
        rw [Coverage.custodyCoverBound, Nat.mul_comm qs q]
        ac_rfl

end ROM
