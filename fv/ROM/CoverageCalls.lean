import ROM.Digit

/-!
# The message-dependent calls of the honest computations

Three calls of the table of spec section 3 depend on a signed message: the randomizer, the first
digest stage I and the digest D. This file says which of them the honest computations evaluate.

Plan: `fv/plans/proof-coverage.md` (B3); `fv/plans/proof-direct.md` (hop G2 → G3).

The declarations of this file are in the namespace `ROM.Coverage`.

- `pointRole S p` is the role of the call that evaluates the point `p`, relative to the public
  seed `S`, and `isMsgPoint S p` says that this role is the randomizer, I or D.
- Key generation and the honest structure evaluate no message-dependent call (`not_msg_keyGen`,
  `not_msg_structureOn`).
- Every message-dependent evaluation of `sign` is the randomizer, the first digest stage or the
  digest of a candidate whose counter comes after rejected candidates only (`msg_sign`). For a
  custody key it is one of the three calls of counter 0 (`msg_sign_custody`).
- For an arbitrary hash family, the randomizer of a custody signature is the candidate of
  counter 0 (`sign_custody_R`). A cache that settles `sign` holds the three points of counter 0
  (`sign_cached`, `sign_custody_cached`).

The proof follows the classification of digit-hash evaluations in `ROM/Digit.lean`. A computation
that uses none of the three calls is the same under two hash families that agree on the other
roles for the public seed `S` (`AgreeOffMsg`, the lemmas `*_congr`, each by unfolding). With the
logging family and the family that logs everything but message-dependent points (`quietImpl`),
this shows that its logged run has no message-dependent entry (`logs_of_congr`). The evaluations
of the randomizer search are followed directly (`logs_searchFrom_msg`): the search evaluates a
candidate only after the key rejected every smaller counter.
-/

open OracleSpec OracleComp

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

namespace Coverage

/-! ## Message-dependent points -/

/-- The role of the call that evaluates a point, relative to the public seed `S`. -/
def pointRole (S : Node) (p : Point) : Option Enc.Role := (Enc.decode S p).map Enc.role

/-- A point of one of the three message-dependent calls: the randomizer, the first digest stage
I, the digest D. -/
def isMsgPoint (S : Node) (p : Point) : Bool :=
  pointRole S p == some .randomizer || pointRole S p == some .I || pointRole S p == some .D

/-- The point of a call of the key with public seed `S` has the role of the call. -/
theorem pointRole_point {S : Node} {c : Call} (h : Enc.OfSeed S c) :
    pointRole S c.point = some (Enc.role c) := by
  rw [pointRole, Enc.decode_point S c (Enc.decodable_of_ofSeed h)]
  rfl

/-- The message-dependent roles: the randomizer, I and D. -/
def isMsgRole : Enc.Role → Bool
  | .randomizer | .I | .D => true
  | _ => false

/-- The point of a call of the key with public seed `S` is message-dependent exactly when the
role of the call is. -/
theorem isMsgPoint_point {S : Node} {c : Call} (h : Enc.OfSeed S c) :
    isMsgPoint S c.point = isMsgRole (Enc.role c) := by
  rw [isMsgPoint, pointRole_point h]
  cases c <;> rfl

/-! ## Computations that use no message-dependent call -/

section Congr

variable {m : Type → Type} [Monad m]

/-- Two hash families that agree on every role except the randomizer, I and D, for calls with the
public seed `S`. -/
structure AgreeOffMsg (S : Node) (H₁ H₂ : Hashes m) : Prop where
  F : ∀ A X, H₁.F S A X = H₂.F S A X
  G : ∀ A V c, H₁.G S A V c = H₂.G S A V c
  H : ∀ A L R, H₁.H S A L R = H₂.H S A L R
  T : ∀ A X, H₁.T S A X = H₂.T S A X
  paramHash : H₁.paramHash = H₂.paramHash
  seed : ∀ K mode role hashP, H₁.seed K mode role hashP = H₂.seed K mode role hashP
  sibling : ∀ prf A, H₁.sibling prf S A = H₂.sibling prf S A

variable {H₁ H₂ : Hashes m}

/-- `forsParent` uses no message-dependent call. -/
theorem forsParent_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (p : Position) :
    forsParent H₁ S p = forsParent H₂ S p := by
  funext i j L R
  simp only [forsParent, h.H]

/-- `treeParent` uses no message-dependent call. -/
theorem treeParent_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (p : Position) :
    treeParent H₁ S p = treeParent H₂ S p := by
  funext i j L R
  simp only [treeParent, h.H]

/-- `derivedSibling` uses no message-dependent call. -/
theorem derivedSibling_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (prf : Node) (p : Position) :
    derivedSibling H₁ S prf p = derivedSibling H₂ S prf p := by
  funext i
  simp only [derivedSibling, h.sibling]

/-- `otsAttempt` uses no message-dependent call. -/
theorem otsAttempt_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (p : Position) (V : Node) :
    otsAttempt H₁ S p V = otsAttempt H₂ S p V := by
  funext c
  simp only [otsAttempt, digitHash, h.G]

/-- `otsCounter` uses no message-dependent call. -/
theorem otsCounter_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (p : Position) (V : Node) :
    otsCounter H₁ S p V = otsCounter H₂ S p V := by
  simp only [otsCounter, otsAttempt_congr h]

variable {k : Seeds} (h : AgreeOffMsg k.S H₁ H₂)
include h

/-- `forsSign` uses no message-dependent call. -/
theorem forsSign_congr (p : Position) (indices : Vector ℕ 18) :
    forsSign H₁ k p indices = forsSign H₂ k p indices := by
  simp only [forsSign, forsTree, forsSecret, forsLeaf, forsParent_congr h, forsPublicKey, h.F,
    h.T]

/-- `otsChainValue` uses no message-dependent call. -/
theorem otsChainValue_congr (p : Position) (i s : ℕ) :
    otsChainValue H₁ k p i s = otsChainValue H₂ k p i s := by
  simp only [otsChainValue, otsSecret, chain, h.F]

/-- `xmssTree` uses no message-dependent call. -/
theorem xmssTree_congr (p : Position) : xmssTree H₁ k p = xmssTree H₂ k p := by
  simp only [xmssTree, otsLeaf, otsChainValue, otsSecret, chain, otsPublicKey,
    treeParent_congr h, derivedSibling_congr h, h.F, h.T]

/-- `xmssRoot` uses no message-dependent call. -/
theorem xmssRoot_congr (layer : Fin 3) (tree : UInt32) :
    xmssRoot H₁ k layer tree = xmssRoot H₂ k layer tree := by
  simp only [xmssRoot, xmssTree_congr h]

/-- `signedNode` uses no message-dependent call. -/
theorem signedNode_congr (p : Position) : signedNode H₁ k p = signedNode H₂ k p := by
  simp only [signedNode, xmssRoot, forsSign_congr h, xmssTree_congr h]

/-- `otsSign` uses no message-dependent call. -/
theorem otsSign_congr (p : Position) (V : Node) : otsSign H₁ k p V = otsSign H₂ k p V := by
  simp only [otsSign, otsCounter_congr h, otsChainValue_congr h]

/-- `xmssSign` uses no message-dependent call. -/
theorem xmssSign_congr (p : Position) (V : Node) : xmssSign H₁ k p V = xmssSign H₂ k p V := by
  simp only [xmssSign, otsSign_congr h, xmssTree_congr h]

/-- `structureAt` uses no message-dependent call. -/
theorem structureAt_congr (J : UInt32) : structureAt H₁ k J = structureAt H₂ k J := by
  simp only [structureAt, forsSign_congr h, xmssTree_congr h, signedNode_congr h,
    otsCounter_congr h]

/-- `structureOn` uses no message-dependent call. -/
theorem structureOn_congr (positions : List UInt32) :
    structureOn H₁ k positions = structureOn H₂ k positions := by
  have hf : structureAt H₁ k = structureAt H₂ k := funext (structureAt_congr h)
  simp only [structureOn, hf]

omit h in
/-- `keyGen` uses no message-dependent call. -/
theorem keyGen_congr {S : Node} (h : AgreeOffMsg S H₁ H₂) (K : Vector UInt8 40) (mode : Mode) :
    keyGen H₁ K S mode = keyGen H₂ K S mode := by
  have hx : ∀ skSeed skPrf : Node,
      xmssRoot H₁ ({ mode, S, skSeed, skPrf } : Seeds) 2 0 =
        xmssRoot H₂ ({ mode, S, skSeed, skPrf } : Seeds) 2 0 :=
    fun skSeed skPrf => xmssRoot_congr (k := { mode, S, skSeed, skPrf }) h 2 0
  simp only [keyGen, deriveSeeds, h.paramHash, h.seed, hx]

end Congr

/-! ## Logging everything but message-dependent points -/

section Quiet

variable (S : Node) (f : QueryImpl hashSpec Id)

/-- The table `f` as a handler that appends every evaluation to a log, except the evaluations at
message-dependent points relative to the public seed `S`. -/
def quietImpl : QueryImpl hashSpec (StateT (Array Query) Id) :=
  ⟨fun point => if isMsgPoint S point = true then (do
      let out ← (f point : Id point.Out)
      return out) else logImpl f point⟩

/-- At a point that is not message-dependent, the quiet handler is the logging handler. -/
theorem query_quietImpl {point : Point} (h : isMsgPoint S point = false) :
    (Hashes.ofImpl (logImpl f)).query point = (Hashes.ofImpl (quietImpl S f)).query point := by
  cases point <;> simp [Hashes.query, Hashes.ofImpl, quietImpl, h]

/-- At the point of a call of the key with public seed `S` whose role is not message-dependent,
the quiet handler is the logging handler. -/
theorem query_quietImpl_call {c : Call} (hS : Enc.OfSeed S c)
    (hr : isMsgRole (Enc.role c) = false) :
    (Hashes.ofImpl (logImpl f)).query c.point = (Hashes.ofImpl (quietImpl S f)).query c.point :=
  query_quietImpl S f ((isMsgPoint_point hS).trans hr)

/-- The logging hash functions and the quiet ones agree on every role except the randomizer, I
and D, for calls with the public seed `S`. -/
theorem agreeOffMsg_quiet :
    AgreeOffMsg S (Hashes.ofImpl (logImpl f)) (Hashes.ofImpl (quietImpl S f)) where
  F A X := query_quietImpl_call S f (c := .F S A X) rfl rfl
  G A V c := query_quietImpl_call S f (c := .G S A V c) rfl rfl
  H A L R := query_quietImpl_call S f (c := .H S A L R) rfl rfl
  T A X := congrArg (first20 <$> ·) (query_quietImpl_call S f (c := .T S A X) rfl rfl)
  paramHash := query_quietImpl_call S f (c := .paramHash) trivial rfl
  seed K mode role hashP := congrArg (first20 <$> ·)
    (query_quietImpl_call S f (c := .seed K mode role hashP) trivial rfl)
  sibling prf A := congrArg (first20 <$> ·)
    (query_quietImpl_call S f (c := .sibling prf S A) rfl rfl)

/-- **A computation that uses no message-dependent call logs no message-dependent point.** Let
`g` be a natural computation that is the same under hash families that agree off the randomizer,
I and D for the public seed `S`. Its logged run returns the value of the plain run, and every
entry it logs satisfies any predicate that holds at the points that are not message-dependent. -/
theorem logs_of_congr {α : Type} {g : (m : Type → Type) → [Monad m] → Hashes m → m α}
    (hg : Natural g)
    (hcongr : g (StateT (Array Query) Id) (Hashes.ofImpl (logImpl f)) =
      g (StateT (Array Query) Id) (Hashes.ofImpl (quietImpl S f)))
    {P : Query → Prop} (hP : ∀ q, isMsgPoint S q.point = false → P q) :
    Classify.Logs P (g (StateT (Array Query) Id) (Hashes.ofTable f).logging)
      (fun a => a = (g Id (Hashes.ofTable f)).run) := by
  have himpl : ∀ t log, ((quietImpl S f t).run log).run.1 = (f t).run ∧
      ∀ q ∈ ((quietImpl S f t).run log).run.2, q ∈ log ∨ isMsgPoint S q.point = false := by
    intro t log
    by_cases ht : isMsgPoint S t = true
    · simp only [quietImpl, ht, ite_true]
      exact ⟨rfl, fun q hq => .inl hq⟩
    · simp only [quietImpl, ht]
      refine ⟨rfl, fun q hq => ?_⟩
      rcases Array.mem_push.mp hq with hq | rfl
      · exact .inl hq
      · exact .inr (by simpa using ht)
  intro log hlog
  rw [← ofImpl_logImpl, hcongr, ← hg.simulateQ_oracle_hash, ← hg.simulateQ_oracle_hash]
  obtain ⟨h1, h2⟩ := Digit.run_simulateQ_of_step f (quietImpl S f)
    (fun q => isMsgPoint S q.point = false) himpl _ log
  exact ⟨h1, fun q hq => (h2 q hq).elim (hlog q) (hP q)⟩

end Quiet

/-! ## The message-dependent evaluations of the honest computations -/

section MsgCalls

open Classify

/-- The randomizer candidate of counter `c`. -/
def candidateR (H : Hashes Id) (sk : SecretKey) (M : Bytes) (c : UInt32) : Node :=
  (H.randomizer sk.skPrf sk.S M c).run

/-- The first digest stage of the randomizer candidate of counter `c`. -/
def candidateI (H : Hashes Id) (sk : SecretKey) (M : Bytes) (c : UInt32) : Vector UInt8 64 :=
  (H.I (candidateR H sk M c) sk.publicKey M).run

/-- The digest of the randomizer candidate of counter `c`. -/
def candidateD (H : Hashes Id) (sk : SecretKey) (M : Bytes) (c : UInt32) : Vector UInt8 64 :=
  (H.D (candidateR H sk M c) sk.S (candidateI H sk M c)).run

/-- The value of `randomizerCandidate` at counter `c`: the candidate and its digest, if the key
accepts the position of the digest. -/
theorem randomizerCandidate_run (H : Hashes Id) (sk : SecretKey) (M : Bytes) (c : UInt32) :
    (randomizerCandidate H sk M c).run =
      if acceptsPosition sk.mode (positionJ (candidateD H sk M c)) then
        some (candidateR H sk M c, candidateD H sk M c)
      else none :=
  rfl

/-- **A classified message-dependent evaluation.** If the evaluation `q` is at a
message-dependent point, it is the randomizer, the first digest stage or the digest of the
candidate of some counter `c`, and the key rejects the candidate of every counter below `c`. -/
def MsgOk (H : Hashes Id) (sk : SecretKey) (M : Bytes) (q : Query) : Prop :=
  isMsgPoint sk.S q.point = true → ∃ c : UInt32,
    (∀ c' < c, acceptsPosition sk.mode (positionJ (candidateD H sk M c')) = false) ∧
      (q.point = (Call.randomizer sk.skPrf sk.S M c).point ∨
        q.point = (Call.I (candidateR H sk M c) sk.publicKey M).point ∨
        q.point = (Call.D (candidateR H sk M c) sk.S (candidateI H sk M c)).point)

/-- An evaluation at a point that is not message-dependent is classified. -/
theorem msgOk_of_not_msg {H : Hashes Id} {sk : SecretKey} {M : Bytes} (q : Query)
    (h : isMsgPoint sk.S q.point = false) : MsgOk H sk M q := fun h' => by
  rw [h] at h'
  cases h'

/-- The logged run of `randomizerCandidate` at a counter below which the key rejects every
candidate: it evaluates the randomizer, the first digest stage and the digest of that counter,
and returns the value of the plain run. -/
theorem logs_randomizerCandidate_msg (H : Hashes Id) (sk : SecretKey) (M : Bytes) (c : UInt32)
    (hlt : ∀ c' < c, acceptsPosition sk.mode (positionJ (candidateD H sk M c')) = false) :
    Logs (MsgOk H sk M) (randomizerCandidate H.logging sk M c)
      (fun r => r = (randomizerCandidate H sk M c).run) := by
  unfold randomizerCandidate
  refine Logs.bind (Q := fun R => R = candidateR H sk M c)
    ((logs_query H (Call.randomizer sk.skPrf sk.S M c).point
      fun _ => ⟨c, hlt, .inl rfl⟩).map (by rintro _ rfl; rfl)) ?_
  rintro _ rfl
  unfold messageDigest
  refine Logs.bind (Q := fun D => D = candidateD H sk M c) (Logs.bind
    (logs_query H (Call.I (candidateR H sk M c) sk.publicKey M).point
      fun _ => ⟨c, hlt, .inr (.inl rfl)⟩) ?_) ?_
  · rintro _ rfl
    exact logs_query H (Call.D (candidateR H sk M c) sk.S (candidateI H sk M c)).point
      fun _ => ⟨c, hlt, .inr (.inr rfl)⟩
  · rintro _ rfl
    exact Logs.pure rfl

/-- The logged randomizer search from a counter below which the key rejects every candidate:
every message-dependent evaluation belongs to a candidate that comes after rejected candidates
only. -/
theorem logs_searchFrom_msg (H : Hashes Id) (sk : SecretKey) (M : Bytes) (fuel : ℕ) (c₀ : UInt32)
    (hlt : ∀ c' < c₀, acceptsPosition sk.mode (positionJ (candidateD H sk M c')) = false) :
    Logs (MsgOk H sk M) (searchFrom (randomizerCandidate H.logging sk M) fuel c₀)
      (fun _ => True) := by
  induction fuel generalizing c₀ with
  | zero => exact Logs.pure trivial
  | succ fuel ih =>
    unfold searchFrom
    refine Logs.bind (logs_randomizerCandidate_msg H sk M c₀ hlt) ?_
    rintro (_ | result) hr
    · refine ih (c₀ + 1) fun c' hc' => ?_
      have h1 : c'.toNat < (c₀ + 1).toNat := UInt32.lt_iff_toNat_lt.mp hc'
      have h2 : (c₀ + 1).toNat ≤ c₀.toNat + 1 := by
        rw [UInt32.toNat_add]
        exact Nat.mod_le _ _
      rcases Nat.lt_or_ge c'.toNat c₀.toNat with h | h
      · exact hlt c' (UInt32.lt_iff_toNat_lt.mpr h)
      · obtain rfl : c' = c₀ := UInt32.toNat_inj.mp (by omega)
        rw [randomizerCandidate_run] at hr
        by_contra hq
        rw [ite_eq_left (by simpa using hq)] at hr
        cases hr
    · exact Logs.pure trivial

/-- The logged run of `findRandomizer`. -/
theorem logs_findRandomizer_msg (H : Hashes Id) (sk : SecretKey) (M : Bytes) :
    Logs (MsgOk H sk M) (findRandomizer H.logging sk M) (fun _ => True) :=
  logs_searchFrom_msg H sk M _ 0 fun c' hc' => absurd hc' (by simp)

variable (f : QueryImpl hashSpec Id)

/-- The logged run of `forsSign` has no message-dependent evaluation. -/
theorem logs_forsSign_msg (k : Seeds) (p : Position) (indices : Vector ℕ 18) {P : Query → Prop}
    (hP : ∀ q, isMsgPoint k.S q.point = false → P q) :
    Logs P (forsSign (Hashes.ofTable f).logging k p indices)
      (fun a => a = (forsSign (Hashes.ofTable f) k p indices).run) :=
  logs_of_congr k.S f (forsSign_natural k p indices)
    (forsSign_congr (agreeOffMsg_quiet k.S f) p indices) hP

/-- The logged run of `xmssSign` has no message-dependent evaluation. -/
theorem logs_xmssSign_msg (k : Seeds) (p : Position) (V : Node) {P : Query → Prop}
    (hP : ∀ q, isMsgPoint k.S q.point = false → P q) :
    Logs P (xmssSign (Hashes.ofTable f).logging k p V)
      (fun a => a = (xmssSign (Hashes.ofTable f) k p V).run) :=
  logs_of_congr k.S f (xmssSign_natural k p V)
    (xmssSign_congr (agreeOffMsg_quiet k.S f) p V) hP

/-- **The message-dependent evaluations of signing are evaluations of the randomizer search.** -/
theorem logs_signDetail_msg (sk : SecretKey) (M : Bytes) :
    Logs (MsgOk (Hashes.ofTable f) sk M) (signDetail (Hashes.ofTable f).logging sk M)
      (fun _ => True) := by
  have hP := fun q => msgOk_of_not_msg (H := Hashes.ofTable f) (sk := sk) (M := M) q
  unfold signDetail
  refine Logs.bind (logs_findRandomizer_msg _ sk M) ?_
  rintro (_ | ⟨rc, R, D⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_forsSign_msg f sk.toSeeds _ _ hP) ?_
  rintro ⟨V0, fors⟩ -
  refine Logs.bind (logs_xmssSign_msg f sk.toSeeds _ _ hP) ?_
  rintro (_ | ⟨layer0, V1⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_xmssSign_msg f sk.toSeeds _ _ hP) ?_
  rintro (_ | ⟨layer1, V2⟩) -
  · exact Logs.pure trivial
  refine Logs.bind (logs_xmssSign_msg f sk.toSeeds _ _ hP) ?_
  rintro (_ | ⟨layer2, V3⟩) -
  · exact Logs.pure trivial
  exact Logs.pure trivial

/-- **The message-dependent evaluations of `sign`**, in both key modes: each is the randomizer,
the first digest stage or the digest of the candidate of some counter, and the key rejects the
candidate of every smaller counter. -/
theorem msg_sign (sk : SecretKey) (M : Bytes) :
    ∀ q ∈ trace (sign (Hashes.ofTable f).logging sk M), MsgOk (Hashes.ofTable f) sk M q := by
  refine Logs.trace (Q := fun _ => True) ?_
  unfold sign
  exact Logs.bind (logs_signDetail_msg f sk M) fun _ _ => Logs.pure trivial

/-- The message-dependent evaluations of a custody `sign` are the randomizer of counter 0, its
first digest stage and its digest. -/
theorem msg_sign_custody (f : QueryImpl hashSpec Id) (sk : SecretKey) (hmode : sk.mode = .custody)
    (M : Bytes) :
    let H := Hashes.ofTable f
    let R := (H.randomizer sk.skPrf sk.S M 0).run
    let I := (H.I R sk.publicKey M).run
    ∀ q ∈ trace (sign H.logging sk M), isMsgPoint sk.S q.point = true →
      q.point = (Call.randomizer sk.skPrf sk.S M 0).point ∨
      q.point = (Call.I R sk.publicKey M).point ∨
      q.point = (Call.D R sk.S I).point := by
  intro H R I q hq hmsg
  obtain ⟨c, hlt, h⟩ := msg_sign f sk M q hq hmsg
  obtain rfl : c = 0 := by
    by_contra hc
    have h0 := hlt 0 (UInt32.lt_iff_toNat_lt.mpr
      (Nat.pos_of_ne_zero fun h0 => hc (UInt32.toNat_inj.mp h0)))
    rw [hmode, Prob.acceptsPosition_custody] at h0
    cases h0
  exact h

/-- Key generation evaluates no message-dependent call. -/
theorem not_msg_keyGen (f : QueryImpl hashSpec Id) (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    ∀ q ∈ trace (keyGen (Hashes.ofTable f).logging K S mode), isMsgPoint S q.point = false :=
  (logs_of_congr S f (natural_keyGen K S mode) (keyGen_congr (agreeOffMsg_quiet S f) K mode)
    (P := fun q => isMsgPoint S q.point = false) fun _ h => h).trace

/-- The honest structure evaluates no message-dependent call. -/
theorem not_msg_structureOn (f : QueryImpl hashSpec Id) (k : Seeds) (positions : List UInt32) :
    ∀ q ∈ trace (structureOn (Hashes.ofTable f).logging k positions),
      isMsgPoint k.S q.point = false :=
  (logs_of_congr k.S f (natural_structureOn k positions)
    (structureOn_congr (agreeOffMsg_quiet k.S f) positions)
    (P := fun q => isMsgPoint k.S q.point = false) fun _ h => h).trace

end MsgCalls

/-! ## The first candidate, for an arbitrary hash family -/

section First

/-- The randomizer of a custody signature is the candidate of counter 0. -/
theorem sign_custody_R (H : Hashes Id) (sk : SecretKey) (hmode : sk.mode = .custody) (M : Bytes)
    {σ : Signature} (h : (sign H sk M).run = some σ) :
    σ.R = (H.randomizer sk.skPrf sk.S M 0).run := by
  have hs : (sign H sk M).run = (signDetail H sk M).run.map (·.signature) := rfl
  rw [hs] at h
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨D, hfr, -⟩ := Bonsai.SpecLemmas.signDetail_eq_some H sk M d hd
  have hmin := ((Bonsai.SpecLemmas.smallestCounter_eq_some _ _ _).mp hfr).2
  have hc : d.randomizerCounter = 0 := by
    by_contra hc
    have h0 := hmin 0 (UInt32.lt_iff_toNat_lt.mpr
      (Nat.pos_of_ne_zero fun h0 => hc (UInt32.toNat_inj.mp h0)))
    rw [randomizerCandidate_run, hmode, Prob.acceptsPosition_custody] at h0
    cases h0
  rw [hc] at hfr
  exact (Bonsai.SpecLemmas.findRandomizer_eq_some H sk M 0 _ _ hfr).1

/-- A primitive of the hash functions read from a cache returns the entry of the cache. -/
theorem query_ofCache (c : hashSpec.QueryCache) (point : Point) :
    (Hashes.ofCache c).query point = c point := by
  cases point <;> rfl

/-- Read from a cache: a `sign` that the cache settles finds in the cache the randomizer point of
counter 0, the point of its first digest stage and the point of its digest. It holds in both key
modes. -/
theorem sign_cached {c : hashSpec.QueryCache} {sk : SecretKey} {M : Bytes}
    {r : Option Signature} (h : sign (Hashes.ofCache c) sk M = some r) :
    ∃ (y x d : Vector UInt8 64),
      c (Call.randomizer sk.skPrf sk.S M 0).point = some y ∧
      c (Call.I (first20 y) sk.publicKey M).point = some x ∧
      c (Call.D (first20 y) sk.S x).point = some d := by
  unfold sign at h
  obtain ⟨_, hd, -⟩ := Option.bind_eq_some_iff.mp h
  unfold signDetail at hd
  obtain ⟨found, hfr, -⟩ := Option.bind_eq_some_iff.mp hd
  have hfr' : searchFrom (randomizerCandidate (Hashes.ofCache c) sk M) (4294967295 + 1) 0 =
      some found := hfr
  rw [searchFrom_option_succ] at hfr'
  obtain ⟨_, h0, -⟩ := Option.bind_eq_some_iff.mp hfr'
  unfold randomizerCandidate at h0
  obtain ⟨R, hR, h0⟩ := Option.bind_eq_some_iff.mp h0
  obtain ⟨D, hD, -⟩ := Option.bind_eq_some_iff.mp h0
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hR
  unfold messageDigest at hD
  obtain ⟨x, hx, hD⟩ := Option.bind_eq_some_iff.mp hD
  exact ⟨y, x, D, (query_ofCache c _).symm.trans hy, (query_ofCache c _).symm.trans hx,
    (query_ofCache c _).symm.trans hD⟩

/-- Read from a cache: a custody `sign` that the cache settles finds in the cache the randomizer
point of counter 0, the point of its first digest stage and the point of its digest. -/
theorem sign_custody_cached {c : hashSpec.QueryCache} {sk : SecretKey}
    (_hmode : sk.mode = .custody) {M : Bytes} {r : Option Signature}
    (h : sign (Hashes.ofCache c) sk M = some r) :
    ∃ (y x d : Vector UInt8 64),
      c (Call.randomizer sk.skPrf sk.S M 0).point = some y ∧
      c (Call.I (first20 y) sk.publicKey M).point = some x ∧
      c (Call.D (first20 y) sk.S x).point = some d :=
  sign_cached h

end First

end Coverage

end ROM
