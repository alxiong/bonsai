import ROM.CoverageCalls
import ROM.CoveragePairs
import ROM.SecretsSplit

/-!
# The signer's message-dependent points on the run of the direct finish

The structure of the log of owners of `ROM.directRun` at the three message-dependent calls of a
custody signer: the randomizer, the first digest stage I and the digest D.

Plan: `fv/plans/proof-coverage.md` (B3: freshness of the signing digests, the three cases that
need separate treatment); `fv/plans/proof-direct.md` (hop G2 → G3).

For a custody key `sk` and a message `M`, the signer evaluates, in this order, the randomizer
point `randPt sk M`, the first-stage point `iPt sk R M` at the randomizer `R` it read, and the
digest point `dPt sk R x` at the first-stage digest `x` it read. The declarations are in the
namespace `ROM.Coverage`.

- `Sound s`: every logged point is cached, every cached point is logged, and no point is logged
  twice. Every run from the empty state ends in a sound state.
- `Before log a b`: the point `b` is logged with an honest owner, or it is logged before the
  entry of the point `a`.
- `SignInv sk signed s`: the invariant of the signing oracle. Every message-dependent point that
  the signing oracle sampled is one of the three points of a signed message (`prov`); the
  first-stage point of a randomizer that the signing oracle sampled is logged before it or by an
  honest owner (`yx`); and the digest point of a first-stage digest that the signing oracle
  sampled is logged before it or by an honest owner (`xd`).
- `signInv_ext`, `signInv_sign`: the invariant is kept by queries of other owners and by a run
  of the signing oracle of a custody key.
- `run_facts`: every run of the direct finish of a custody key ends in a sound state that
  satisfies the invariant for the messages of its signing log, and in which every
  message-dependent point with an honest owner was sampled by the signing oracle.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai Bonsai.Coverage

namespace Coverage

attribute [local irreducible] allPositions

/-! ## The three points of a signed message -/

/-- The randomizer point of counter 0 for the message `M`. -/
def randPt (sk : SecretKey) (M : Bytes) : Point := (Call.randomizer sk.skPrf sk.S M 0).point

/-- The point of the first digest stage for the randomizer `R` and the message `M`. -/
def iPt (sk : SecretKey) (R : Node) (M : Bytes) : Point := (Call.I R sk.publicKey M).point

/-- The point of the digest for the randomizer `R` and the first-stage digest `x`. -/
def dPt (sk : SecretKey) (R : Node) (x : Vector UInt8 64) : Point := (Call.D R sk.S x).point

variable {sk : SecretKey}

theorem pointRole_randPt (M : Bytes) : pointRole sk.S (randPt sk M) = some .randomizer :=
  pointRole_point (c := .randomizer sk.skPrf sk.S M 0) rfl

theorem pointRole_iPt (R : Node) (M : Bytes) : pointRole sk.S (iPt sk R M) = some .I :=
  pointRole_point (c := .I R sk.publicKey M) rfl

theorem pointRole_dPt (R : Node) (x : Vector UInt8 64) : pointRole sk.S (dPt sk R x) = some .D :=
  pointRole_point (c := .D R sk.S x) rfl

theorem randPt_inj {M M' : Bytes} (h : randPt sk M = randPt sk M') : M = M' := by
  have := Enc.point_injOn_ofSeed sk.S (x₁ := .randomizer sk.skPrf sk.S M 0) rfl
    (x₂ := .randomizer sk.skPrf sk.S M' 0) rfl h
  injection this

theorem iPt_inj {R R' : Node} {M M' : Bytes} (h : iPt sk R M = iPt sk R' M') :
    R = R' ∧ M = M' := by
  have := Enc.point_injOn_ofSeed sk.S (x₁ := .I R sk.publicKey M) rfl
    (x₂ := .I R' sk.publicKey M') rfl h
  injection this with h1 _ h3
  exact ⟨h1, h3⟩

theorem dPt_inj {R R' : Node} {x x' : Vector UInt8 64} (h : dPt sk R x = dPt sk R' x') :
    R = R' ∧ x = x' := by
  have := Enc.point_injOn_ofSeed sk.S (x₁ := .D R sk.S x) rfl (x₂ := .D R' sk.S x') rfl h
  injection this with h1 _ h3
  exact ⟨h1, h3⟩

theorem isMsgPoint_of_role {S : Node} {p : Point} {r : Enc.Role} (h : pointRole S p = some r)
    (hr : isMsgRole r = true) : isMsgPoint S p = true := by
  cases r <;> simp_all [isMsgPoint, isMsgRole]

theorem isMsgPoint_randPt (M : Bytes) : isMsgPoint sk.S (randPt sk M) = true :=
  isMsgPoint_of_role (pointRole_randPt M) rfl

theorem isMsgPoint_iPt (R : Node) (M : Bytes) : isMsgPoint sk.S (iPt sk R M) = true :=
  isMsgPoint_of_role (pointRole_iPt R M) rfl

theorem isMsgPoint_dPt (R : Node) (x : Vector UInt8 64) : isMsgPoint sk.S (dPt sk R x) = true :=
  isMsgPoint_of_role (pointRole_dPt R x) rfl

/-! ## Sound states -/

/-- Every logged point is cached, every cached point is logged, and no point is logged twice. -/
structure Sound (s : OwnedCache Owner hashSpec) : Prop where
  logged : s.Logged
  covered : s.Covered
  nodup : (s.log.map Prod.snd).Nodup

theorem sound_empty : Sound (OwnedCache.empty : OwnedCache Owner hashSpec) :=
  ⟨logged_empty, covered_empty, by simp [OwnedCache.empty]⟩

/-- A fresh sample from a sound state gives a sound state. -/
theorem sound_record {s : OwnedCache Owner hashSpec} (hs : Sound s) {o : Owner} {x : Point}
    (hx : s.cache x = none) (u : x.Out) : Sound (s.record o x u) := by
  refine ⟨logged_record hs.logged u, covered_record hs.covered u, ?_⟩
  change ((o, x) :: s.log |>.map Prod.snd).Nodup
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun hmem => ?_, hs.nodup⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  exact ne_of_mem_log hs.logged hx he rfl

/-- Every run from a sound state ends in a sound state. -/
theorem sound_of_mem_support_run {α : Type} (oa : OracleComp ownedGameSpec α)
    {s : OwnedCache Owner hashSpec} (hs : Sound s) {z : α × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec) oa).run s)) : Sound z.2 :=
  OracleComp.simulateQ_run_preservesInv (ownedRomImpl Owner hashSpec) Sound
    (fun t s hs z hz => by
      rcases step_cases t s hz with h | ⟨o, x, u, -, hx, h⟩ <;> rw [h]
      exacts [hs, sound_record hs hx u]) oa s hs z hz

/-- In a sound state, a point has one owner. -/
theorem Sound.owner_eq {s : OwnedCache Owner hashSpec} (hs : Sound s) {o o' : Owner} {p : Point}
    (h : (o, p) ∈ s.log) (h' : (o', p) ∈ s.log) : o = o' := by
  have := List.inj_on_of_nodup_map hs.nodup h h' rfl
  exact (Prod.mk.inj this).1

/-- In a sound state, the log has no duplicate entry. -/
theorem Sound.nodup_log {s : OwnedCache Owner hashSpec} (hs : Sound s) : s.log.Nodup :=
  List.Nodup.of_map _ hs.nodup

/-! ## Order in the log -/

/-- The point `b` is logged with an honest owner, or it is logged before the entry of the point
`a`: the log is newest first, and `b` is in the part after an entry of `a`. -/
def Before (log : List (Owner × Point)) (a b : Point) : Prop :=
  ∃ o, (o, b) ∈ log ∧
    (o.honest = true ∨ ∃ l₁ oa l₂, log = l₁ ++ (oa, a) :: l₂ ∧ (o, b) ∈ l₂)

theorem Before.append {log : List (Owner × Point)} {a b : Point} (h : Before log a b)
    (ext : List (Owner × Point)) : Before (ext ++ log) a b := by
  obtain ⟨o, hmem, h⟩ := h
  refine ⟨o, List.mem_append_right _ hmem, h.imp id ?_⟩
  rintro ⟨l₁, oa, l₂, rfl, hb⟩
  exact ⟨ext ++ l₁, oa, l₂, by simp, hb⟩

/-- A point that is logged in `ext ++ log`, when `a` is an entry of `ext`: it is in `ext`, or it
is before `a`. -/
theorem before_of_mem_append {ext log : List (Owner × Point)} {a b : Point} {oa o : Owner}
    (ha : (oa, a) ∈ ext) (hb : (o, b) ∈ ext ++ log) (hext : (o, b) ∈ ext → o.honest = true) :
    Before (ext ++ log) a b := by
  refine ⟨o, hb, ?_⟩
  rcases List.mem_append.mp hb with h | h
  · exact .inl (hext h)
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    exact .inr ⟨l₁, oa, l₂ ++ log, by simp, List.mem_append_right _ h⟩

/-! ## The invariant of the signing oracle -/

/-- **The invariant of the signing oracle** of the key `sk`, for the signed messages `signed`, in
the state `s`. -/
structure SignInv (sk : SecretKey) (signed : List Bytes) (s : OwnedCache Owner hashSpec) :
    Prop where
  /-- Every message-dependent point that the signing oracle sampled is the randomizer point, the
  first-stage point or the digest point of a signed message, for the answers in the cache. -/
  prov : ∀ p, (Owner.sign, p) ∈ s.log → isMsgPoint sk.S p = true →
    ∃ M ∈ signed, ∃ y x : Vector UInt8 64, s.cache (randPt sk M) = some y ∧
      s.cache (iPt sk (first20 y) M) = some x ∧
      (p = randPt sk M ∨ p = iPt sk (first20 y) M ∨ p = dPt sk (first20 y) x)
  /-- The first-stage point of a randomizer that the signing oracle sampled is logged with an
  honest owner or before the randomizer point. -/
  yx : ∀ (M : Bytes) (y : Vector UInt8 64), s.cache (randPt sk M) = some y →
    (Owner.sign, randPt sk M) ∈ s.log → Before s.log (randPt sk M) (iPt sk (first20 y) M)
  /-- The digest point of a first-stage digest that the signing oracle sampled is logged with an
  honest owner or before the first-stage point. -/
  xd : ∀ (R : Node) (M : Bytes) (x : Vector UInt8 64), s.cache (iPt sk R M) = some x →
    (Owner.sign, iPt sk R M) ∈ s.log → Before s.log (iPt sk R M) (dPt sk R x)

/-- A state in which the signing oracle sampled nothing satisfies the invariant. -/
theorem signInv_of_no_sign {signed : List Bytes} {s : OwnedCache Owner hashSpec}
    (h : ∀ e ∈ s.log, e.1 ≠ Owner.sign) : SignInv sk signed s :=
  ⟨fun _ hp => absurd rfl (h _ hp), fun _ _ _ hp => absurd rfl (h _ hp),
    fun _ _ _ _ hp => absurd rfl (h _ hp)⟩

theorem SignInv.mono {signed signed' : List Bytes} {s : OwnedCache Owner hashSpec}
    (h : SignInv sk signed s) (hsub : signed ⊆ signed') : SignInv sk signed' s :=
  ⟨fun p hp hm => let ⟨M, hM, r⟩ := h.prov p hp hm; ⟨M, hsub hM, r⟩, h.yx, h.xd⟩

/-- A cached value of a logged point of an earlier state is its value in the earlier state. -/
theorem cache_eq_of_le {s s' : OwnedCache Owner hashSpec} (hs : s.Logged)
    (hle : s.cache ≤ s'.cache) {o : Owner} {p : Point} (hmem : (o, p) ∈ s.log) {u : p.Out}
    (hu : s'.cache p = some u) : s.cache p = some u := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hs _ hmem)
  rw [hv, ← hu, hle hv]

/-- **Queries of other owners keep the invariant.** If the state `s'` extends the sound state `s`
by entries that the signing oracle does not own, the invariant passes from `s` to `s'`. -/
theorem signInv_ext {signed : List Bytes} {s s' : OwnedCache Owner hashSpec}
    (h : SignInv sk signed s) (hs : Sound s) (hle : s.cache ≤ s'.cache)
    {ext : List (Owner × Point)} (hlog : s'.log = ext ++ s.log)
    (hext : ∀ e ∈ ext, e.1 ≠ Owner.sign) : SignInv sk signed s' := by
  have hold : ∀ p, (Owner.sign, p) ∈ s'.log → (Owner.sign, p) ∈ s.log := fun p hp => by
    rw [hlog] at hp
    exact (List.mem_append.mp hp).resolve_left fun he => hext _ he rfl
  refine ⟨fun p hp hm => ?_, fun M y hy hp => ?_, fun R M x hx hp => ?_⟩
  · obtain ⟨M, hM, y, x, hy, hx, hcase⟩ := h.prov p (hold p hp) hm
    exact ⟨M, hM, y, x, hle hy, hle hx, hcase⟩
  · rw [hlog]
    exact (h.yx M y (cache_eq_of_le hs.logged hle (hold _ hp) hy) (hold _ hp)).append ext
  · rw [hlog]
    exact (h.xd R M x (cache_eq_of_le hs.logged hle (hold _ hp) hx) (hold _ hp)).append ext

/-- The value of the randomizer of counter 0 under a table. -/
theorem randomizer_ofTable (f : QueryImpl hashSpec Id) (M : Bytes) :
    ((Hashes.ofTable f).randomizer sk.skPrf sk.S M 0).run =
      first20 (f (randPt sk M) : Vector UInt8 64) := rfl

/-- The value of the first digest stage under a table. -/
theorem I_ofTable (f : QueryImpl hashSpec Id) (R : Node) (M : Bytes) :
    ((Hashes.ofTable f).I R sk.publicKey M).run = (f (iPt sk R M) : Vector UInt8 64) := rfl

/-- **A run of the signing oracle of a custody key keeps the invariant**, with the message added
to the signed messages. -/
theorem signInv_sign (hmode : sk.mode = .custody) {signed : List Bytes}
    {s : OwnedCache Owner hashSpec} (h : SignInv sk signed s) (hs : Sound s) (M : Bytes)
    {z : Option Bytes × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (ownedSigningOracle sk M)).run s)) :
    SignInv sk (signed ++ [M]) z.2 := by
  have hs' : Sound z.2 := sound_of_mem_support_run _ hs hz
  have hle : s.cache ≤ z.2.cache := (le_of_mem_support_run _ hz).2
  obtain ⟨hrun, ext, hlog, hown⟩ :=
    tagged_run Owner.sign (signingOracle sk M) (a := z.1) (s' := z.2) hz
  have hsign : signingOracle sk M = (·.map Signature.encode) <$> sign Hashes.oracle sk M := by
    simp [signingOracle]
  rw [hsign] at hrun
  -- the three points are cached at the end
  have hcache := (natural_signingOracle sk M).ofCache_of_mem_support_run hrun
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp hcache
  obtain ⟨y, x, d, hy, hx, hd⟩ := sign_custody_cached hmode hr
  change z.2.cache (randPt sk M) = some y at hy
  change z.2.cache (iPt sk (first20 y) M) = some x at hx
  change z.2.cache (dPt sk (first20 y) x) = some d at hd
  -- every message-dependent point sampled in the run is one of the three
  have hf := tableOf_agrees z.2.cache
  have hfy : (tableOf z.2.cache (randPt sk M) : Vector UInt8 64) = y := hf hy
  have hfx : (tableOf z.2.cache (iPt sk (first20 y) M) : Vector UInt8 64) = x := hf hx
  have hthree : ∀ e ∈ ext, isMsgPoint sk.S e.2 = true →
      e.2 = randPt sk M ∨ e.2 = iPt sk (first20 y) M ∨ e.2 = dPt sk (first20 y) x := by
    intro e he hm
    have hsome : (z.2.cache e.2).isSome = true :=
      hs'.logged e (by rw [hlog]; exact List.mem_append_left _ he)
    obtain ⟨q, hq, hqp⟩ := (natural_signingOracle sk M).sampled_mem_trace hrun hf
      (hown e he).2 hsome
    rw [trace_map] at hq
    have h3 := msg_sign_custody (Hashes.ofTable (tableOf z.2.cache)) sk hmode M q hq (by rw [hqp]; exact hm)
    rw [randomizer_ofTable, hfy, I_ofTable, hfx, hqp] at h3
    exact h3
  have hsignext : ∀ e ∈ ext, e.1 = Owner.sign := fun e he => (hown e he).1
  have hmemext : ∀ {o : Owner} {p : Point}, (o, p) ∈ ext → o.honest = true := fun he => by
    obtain rfl := hsignext _ he
    rfl
  refine ⟨fun p hp hm => ?_, fun M' y' hy' hp => ?_, fun R M' x' hx' hp => ?_⟩
  · rw [hlog] at hp
    rcases List.mem_append.mp hp with he | he
    · exact ⟨M, by simp, y, x, hy, hx, hthree _ he hm⟩
    · obtain ⟨M₁, hM₁, y₁, x₁, hy₁, hx₁, hcase⟩ := h.prov p he hm
      exact ⟨M₁, List.mem_append_left _ hM₁, y₁, x₁, hle hy₁, hle hx₁, hcase⟩
  · rw [hlog] at hp ⊢
    rcases List.mem_append.mp hp with he | he
    · -- the randomizer point was sampled in this run: it is the point of `M`
      have hM : M' = M := by
        rcases hthree _ he (isMsgPoint_randPt M') with h1 | h1 | h1
        · exact randPt_inj h1
        · have := (pointRole_randPt (sk := sk) M').symm.trans
            ((congrArg (pointRole sk.S) h1).trans (pointRole_iPt _ _))
          cases this
        · have := (pointRole_randPt (sk := sk) M').symm.trans
            ((congrArg (pointRole sk.S) h1).trans (pointRole_dPt _ _))
          cases this
      subst hM
      obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hy)
      obtain ⟨o, ho⟩ := hs'.covered (iPt sk (first20 y') M') (by rw [hx]; rfl)
      rw [hlog] at ho
      exact before_of_mem_append he ho hmemext
    · exact (h.yx M' y' (cache_eq_of_le hs.logged hle he hy') he).append ext
  · rw [hlog] at hp ⊢
    rcases List.mem_append.mp hp with he | he
    · have hRM : R = first20 y ∧ M' = M := by
        rcases hthree _ he (isMsgPoint_iPt R M') with h1 | h1 | h1
        · have := (pointRole_iPt (sk := sk) R M').symm.trans
            ((congrArg (pointRole sk.S) h1).trans (pointRole_randPt _))
          cases this
        · exact iPt_inj h1
        · have := (pointRole_iPt (sk := sk) R M').symm.trans
            ((congrArg (pointRole sk.S) h1).trans (pointRole_dPt _ _))
          cases this
      obtain ⟨rfl, rfl⟩ := hRM
      obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
      obtain ⟨o, ho⟩ := hs'.covered (dPt sk (first20 y) x') (by rw [hd]; rfl)
      rw [hlog] at ho
      exact before_of_mem_append he ho hmemext
    · exact (h.xd R M' x' (cache_eq_of_le hs.logged hle he hx') he).append ext

/-! ## The run of the direct finish -/

section Run

variable {A : Adversary}

/-- **The adversary's stage keeps the invariant.** A run of the tagged adversary with the
signing oracle of a custody key, from a sound state that satisfies the invariant for no signed
message, ends in a sound state that satisfies the invariant for the messages of its signing
log. -/
theorem adversary_stage_inv (hmode : sk.mode = .custody) {α : Type}
    (oa : OracleComp (gameSpec + signSpec) α) {s₀ s : OwnedCache Owner hashSpec}
    {out : α × QueryLog signSpec} (hs₀ : Sound s₀) (h₀ : SignInv sk [] s₀)
    (h : (out, s) ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl oa))).run s₀)) :
    Sound s ∧ SignInv sk (out.2.map (·.1)) s := by
  classical
  let allowed : ownedGameSpec.Domain → Prop := fun t => ∀ o x, t = .inr (o, x) → o = .adversary
  let I : QueryLog signSpec → OwnedCache Owner hashSpec → Prop := fun log s =>
    Sound s ∧ SignInv sk (log.map (·.1)) s
  have hoa : AllQueriesSatisfy (simulateQ advTagImpl oa) (Sum.elim allowed fun _ => True) := by
    refine (isQueryBoundP_zero_iff _ _).1 (isQueryBoundP_simulateQ_zero oa fun t => ?_)
    rcases t with (n | point) | M <;>
      refine (isQueryBoundP_query_iff _ _ _).mpr fun hq => absurd ?_ hq
    · intro o x hx
      cases hx
    · intro o x hx
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj hx)
      rfl
    · trivial
  have hI := QueryImpl.holds_of_mem_support_run_add_withLogging (ownedRomImpl Owner hashSpec)
    (ownedSigningOracle sk) (allowed := allowed) I (fun t ht _ s hI z hz => ?_)
    (fun M log s hI z hz => ?_) hoa (log₀ := []) ⟨hs₀, h₀⟩ h
  · simpa [I] using hI
  · obtain ⟨hs, hinv⟩ := hI
    rcases step_cases t s hz with hz | ⟨o, x, u, rfl, hx, hz⟩
    · rw [hz]
      exact ⟨hs, hinv⟩
    · rw [hz]
      refine ⟨sound_record hs hx u, signInv_ext (ext := [(o, x)]) hinv hs
        (QueryCache.le_cacheQuery _ hx) rfl fun e he => ?_⟩
      rw [List.mem_singleton.mp he, show o = Owner.adversary from ht o x rfl]
      exact nofun
  · obtain ⟨hs, hinv⟩ := hI
    refine ⟨sound_of_mem_support_run _ hs hz, ?_⟩
    have := signInv_sign hmode hinv hs M hz
    simpa using this

/-- **The run of the direct finish of a custody key.** Every run ends in a sound state that
satisfies the invariant of the signing oracle for the messages of the signing log, and in which
every message-dependent point with an honest owner was sampled by the signing oracle: key
generation and the honest structure evaluate no message-dependent call. -/
theorem run_facts {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun .custody A)) :
    Sound z.2 ∧ SignInv z.1.sk (z.1.signed.map (·.1)) z.2 ∧
      ∀ o p, (o, p) ∈ z.2.log → o.honest = true → isMsgPoint z.1.sk.S p = true →
        o = Owner.sign := by
  have hSm := sk_S_mode_of_mem_support hz
  have hf := tableOf_agrees z.2.cache
  unfold directRun instrumented at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff, ownedRomImpl_run_liftM, support_map,
    Set.mem_image, tagged_pure] at hz
  obtain ⟨_, ⟨K, -, rfl⟩, _, ⟨S, -, rfl⟩, ⟨sk, s₁⟩, hk, ⟨_, s₁'⟩, hp, ⟨⟨⟨M, sig⟩, signed⟩, s₂⟩,
    ha, ⟨valid, s₃⟩, hv, _, rfl, rfl⟩ := hz
  dsimp only at hk hp ha hv hSm hf ⊢
  obtain ⟨hS, hmode⟩ := hSm
  obtain ⟨hkrun, extk, hextk, hownk⟩ := tagged_run _ _ hk
  obtain ⟨hprun, extp, hextp, hownp⟩ := tagged_run _ _ hp
  have hs₁ : Sound s₁ := sound_of_mem_support_run _ sound_empty hk
  have hs₁' : Sound s₁' := sound_of_mem_support_run _ hs₁ hp
  have hnosign : ∀ e ∈ s₁'.log, e.1 ≠ Owner.sign := by
    intro e he
    rw [hextp, hextk] at he
    simp only [List.mem_append] at he
    rcases he with he | he | he
    · rw [(hownp e he).1]
      exact nofun
    · rw [(hownk e he).1]
      exact nofun
    · simp [OwnedCache.empty] at he
  obtain ⟨hs₂, hinv₂⟩ := adversary_stage_inv hmode _ hs₁' (signInv_of_no_sign hnosign) ha
  obtain ⟨exta, hexta, howna⟩ := adversary_stage sk _ hs₁'.logged ha
  obtain ⟨-, extv, hextv, hownv⟩ := tagged_run _ _ hv
  have hs₃ : Sound s₃ := sound_of_mem_support_run _ hs₂ hv
  have h12 : s₁.cache ≤ s₁'.cache := (le_of_mem_support_run _ hp).2
  have h23 : s₁'.cache ≤ s₂.cache := (le_of_mem_support_run _ ha).2
  have h34 : s₂.cache ≤ s₃.cache := (le_of_mem_support_run _ hv).2
  refine ⟨hs₃, signInv_ext hinv₂ hs₂ h34 hextv fun e he => ?_, fun o p hmem ho hm => ?_⟩
  · rw [(hownv e he).1]
    exact nofun
  · rw [hextv, hexta, hextp, hextk] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with h | h | h | h | h
    · rw [show o = Owner.verify from (hownv _ h).1] at ho
      cases ho
    · rcases howna _ h with h' | ⟨h', -⟩
      · rw [show o = Owner.adversary from h'] at ho
        cases ho
      · exact h'
    · obtain ⟨q, hq, hqp⟩ := (natural_honestStructure sk).sampled_mem_trace hprun
        (agreesWithFn_of_le (h23.trans h34) hf) (hownp _ h).2
        (hs₁'.logged _ (by rw [hextp]; exact List.mem_append_left _ h))
      have := not_msg_structureOn (Hashes.ofTable (tableOf s₃.cache)) sk.toSeeds allPositions q hq
      rw [hqp] at this
      rw [show sk.toSeeds.S = sk.S from rfl, hm] at this
      cases this
    · obtain ⟨q, hq, hqp⟩ := (natural_keyGen K S .custody).sampled_mem_trace hkrun
        (agreesWithFn_of_le (h12.trans (h23.trans h34)) hf) (hownk _ h).2
        (hs₁.logged _ (by rw [hextk]; exact List.mem_append_left _ h))
      have := not_msg_keyGen (Hashes.ofTable (tableOf s₃.cache)) K S .custody q hq
      rw [hqp, ← hS, hm] at this
      cases this
    · simp [OwnedCache.empty] at h

end Run

end Coverage

end ROM
