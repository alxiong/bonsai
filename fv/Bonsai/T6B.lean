import Bonsai.Sim
import VCVio.OracleComp.Constructions.SampleableType.Basic
import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
import ToMathlib.Control.WriterT.Map

/-!
# T6-B: the standard-model experiment

The EU-CMA experiment for a fixed hash family `H : Hashes Id`, and the form of it in which the
hash family of the honest signer is a parameter. Compositional finish.

Plan: `fv/plans/proof-compositional.md`; `fv/plans/proof-direct.md` (the game sequence).

**The experiment.** `experiment H mode A` is the experiment of `Surface/Games.lean` with every
hash query answered by `H`: the key is `keyGen H` of a uniform `K` and a uniform public seed, the
adversary samples uniformly, evaluates the four primitives of `H` at points of its choice and
queries the signing oracle `sign H`, and it wins if `verify H` accepts its output on a message
that was not a signing query. `advantage H mode A` is the probability that it wins. This file does
not import the oracle declaration: `ROM/T7B.lean` proves that `experiment` is
`Surface.Games.experiment` with the hash oracles answered by a table.

**The signer's hash family as a parameter.** The game hops of the compositional finish change
how the honest signer computes its hashes and leave the adversary's hash queries and the final
verification with `H`. The games are therefore instances of three computations in a monad `m`
with a handler `unif` of uniform sampling:

- `forge unif H sgn pk A` runs the adversary on `pk` with its hash queries answered by `H` and its
  signing queries answered by `sgn` and logged, and checks its output with `verify H`;
- `attack unif H Hs A sk` is `forge` with the signing oracle `sign Hs sk`, for a hash family
  `Hs : Hashes m` of the signer;
- `seedsGame unif H Hs A k` computes `PK.root` from the seeds `k` with `Hs`, and then is `attack`.

`experiment_eq` writes the experiment as `attack` with the hash family `lifted H`, which is `H` in
the monad `ProbComp`.

**Lemmas.** The three computations commute with monad morphisms (`map_forge`, `map_attack`,
`map_seedsGame`): a morphism acts on the handler of uniform sampling and on the signer's hash
family. Two hash families that simulate each other on the honest computations (`Bonsai.Sim`) give
the same `attack` and the same `seedsGame` (`Sim.attack_eq`, `Sim.seedsGame_eq`). Key generation
followed by `attack` is the seed derivations followed by `seedsGame` (`keyGen_bind_attack`).
-/

open OracleSpec OracleComp ENNReal

namespace Bonsai.T6B

open Surface Surface.Spec

/-! ## The adversary -/

/-- The hash interface of the adversary: one query for each `Point`, answered in `Point.Out`. It
is the term of `Surface.Oracle.hashSpec`. -/
abbrev pointSpec : OracleSpec Point := Point.Out

/-- The signing oracle: a message is answered with signature bytes, or with `none` for failure. -/
abbrev signSpec : OracleSpec Bytes := Bytes →ₒ Option Bytes

/-- An adversary: from the public-key bytes it outputs a message and signature bytes, using
uniform sampling, the hash interface and the signing oracle. The type of `main` is the type of
`Surface.Games.Adversary.main`. -/
structure Adversary where
  main (pk : Bytes) : OracleComp ((unifSpec + pointSpec) + signSpec) (Bytes × Bytes)

section Games

variable {m : Type → Type} [Monad m]

/-- The hash interface answered by the hash family `H`. -/
def hashImpl (H : Hashes Id) : QueryImpl pointSpec m := ⟨fun point => pure (H.query point).run⟩

/-- The handler of the adversary's oracles in the monad `m`: uniform sampling is answered by
`unif`, a hash query by `H`, and a signing query by `sgn`. The signing queries and their answers
are logged. -/
def advImpl (unif : QueryImpl unifSpec m) (H : Hashes Id) (sgn : Bytes → m (Option Bytes)) :
    QueryImpl ((unifSpec + pointSpec) + signSpec) (WriterT (QueryLog signSpec) m) :=
  (unif + (hashImpl H : QueryImpl pointSpec m)).liftTarget (WriterT (QueryLog signSpec) m) +
    (⟨sgn⟩ : QueryImpl signSpec m).withLogging

/-- The run of the adversary on the public-key bytes `pk` against the signing oracle `sgn`, and
the check of its output: `verify H` accepts it and its message was not a signing query. -/
def forge (unif : QueryImpl unifSpec m) (H : Hashes Id) (sgn : Bytes → m (Option Bytes))
    (pk : Bytes) (A : Adversary) : m Bool := do
  let ((M, sig), signed) ← (simulateQ (advImpl unif H sgn) (A.main pk)).run
  return (verify H pk M sig).run && !signed.wasQueried M

/-- The run of the adversary against the key `sk` and the check of its output. The signing oracle
is the specification's `sign` with the hash family `Hs` of the signer; the adversary's hash
queries and the final verification use `H`. -/
def attack (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m) (A : Adversary)
    (sk : SecretKey) : m Bool :=
  forge unif H (fun M => (·.map Signature.encode) <$> sign Hs sk M) sk.publicKey.encode A

/-- The game from the seeds `k`: `PK.root` is the root of the top tree computed with the hash
family `Hs` of the signer, and then the adversary attacks the key. -/
def seedsGame (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m) (A : Adversary)
    (k : Seeds) : m Bool := do
  let root ← xmssRoot Hs k 2 0
  attack unif H Hs A (keyOf k root)

end Games

/-! ## The experiment -/

/-- **The EU-CMA experiment in the standard model**, for the hash family `H` and a key of mode
`mode`. `K` (40 bytes) and the public seed `S` (20 bytes) are uniform and independent, and the key
is `keyGen H` of them. The adversary receives the public-key bytes, samples uniformly, has its
hash queries answered by `H`, and has a signing query `M` answered by `sign H` under the key, with
the signature encoded. It wins if `verify H` accepts its output under the public key and its
message was never a signing query. -/
def experiment (H : Hashes Id) (mode : Mode) (A : Adversary) : ProbComp Bool := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk := (keyGen H K S mode).run
  let pk := sk.publicKey.encode
  let ((M, sig), signed) ← (simulateQ (advImpl (QueryImpl.id' unifSpec) H fun M =>
    pure (((sign H sk M).run).map Signature.encode)) (A.main pk)).run
  return (verify H pk M sig).run && !signed.wasQueried M

/-- The EU-CMA advantage against the hash family `H`: the probability that the adversary wins. -/
noncomputable def advantage (H : Hashes Id) (mode : Mode) (A : Adversary) : ℝ≥0∞ :=
  Pr{let win ← experiment H mode A}[win = true]

/-! ## Monad morphisms -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]

/-- The hash family `H` in the monad `m`. -/
def lifted (H : Hashes Id) : Hashes m := H.map (MonadHom.pure m)

/-- A monad morphism leaves the hash family `H`. -/
theorem lifted_map (F : m →ᵐ n) (H : Hashes Id) : (lifted H : Hashes m).map F = lifted H := by
  simp [lifted, Hashes.map]

/-- A monad morphism acts on `forge` through the handler of uniform sampling and the signing
oracle. -/
theorem map_forge (F : m →ᵐ n) (unif : QueryImpl unifSpec m) (H : Hashes Id)
    (sgn : Bytes → m (Option Bytes)) (pk : Bytes) (A : Adversary) :
    F (forge unif H sgn pk A) = forge ⟨fun t => F (unif t)⟩ H (fun M => F (sgn M)) pk A := by
  have h := simulateQ_natural (advImpl unif H sgn) (WriterT.mapBaseAppendHom F) (A.main pk)
  have hi : (⟨fun t => WriterT.mapBaseAppendHom F (advImpl unif H sgn t)⟩ :
      QueryImpl ((unifSpec + pointSpec) + signSpec) (WriterT (QueryLog signSpec) n)) =
      advImpl ⟨fun t => F (unif t)⟩ H (fun M => F (sgn M)) := by
    ext t : 1
    apply WriterT.ext
    rcases t with (t | point) | M
    · simp [advImpl]
    · simp [advImpl, hashImpl]
    · simp [advImpl]
  rw [hi] at h
  simp only [forge, MonadHom.mmap_bind, MonadHom.mmap_pure]
  rw [← h]
  rfl

/-- A monad morphism acts on `attack` through the handler of uniform sampling and the signer's
hash family. -/
theorem map_attack (F : m →ᵐ n) (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m)
    (A : Adversary) (sk : SecretKey) :
    F (attack unif H Hs A sk) = attack ⟨fun t => F (unif t)⟩ H (Hs.map F) A sk := by
  simp only [attack, map_forge, MonadHom.mmap_map, map_sign]

/-- A monad morphism acts on `seedsGame` through the handler of uniform sampling and the signer's
hash family. -/
theorem map_seedsGame (F : m →ᵐ n) (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m)
    (A : Adversary) (k : Seeds) :
    F (seedsGame unif H Hs A k) = seedsGame ⟨fun t => F (unif t)⟩ H (Hs.map F) A k := by
  simp only [seedsGame, MonadHom.mmap_bind, map_xmssRoot, map_attack]

end Natural

/-- The experiment is `attack` on the generated key, with the hash family `H` of the signer. -/
theorem experiment_eq (H : Hashes Id) (mode : Mode) (A : Adversary) :
    experiment H mode A = (do
      let K ← $ᵗ Vector UInt8 40
      let S ← $ᵗ Node
      attack (QueryImpl.id' unifSpec) H (lifted H) A (keyGen H K S mode).run) := by
  have hs : ∀ (sk : SecretKey) (M : Bytes),
      (·.map Signature.encode) <$> sign (lifted H : Hashes ProbComp) sk M =
        pure (((sign H sk M).run).map Signature.encode) := fun sk M => by
    rw [lifted, ← map_sign, MonadHom.pure_apply, map_pure]
  simp only [experiment, attack, forge, hs]

/-! ## Hash families that simulate each other -/

section Sim

variable {m : Type → Type} [Monad m] {Hs Hs' : Hashes m} {k k' : Seeds}

/-- Hash families of the signer that simulate each other give the same attack on the key with
root `root`. -/
theorem _root_.Bonsai.Sim.attack_eq (h : Sim Hs Hs' k k') (unif : QueryImpl unifSpec m)
    (H : Hashes Id) (A : Adversary) (root : Node) :
    attack unif H Hs' A (keyOf k' root) = attack unif H Hs A (keyOf k root) := by
  have hs : (fun M => (·.map Signature.encode) <$> sign Hs' (keyOf k' root) M) =
      fun M => (·.map Signature.encode) <$> sign Hs (keyOf k root) M :=
    funext fun M => congrArg _ (h.sign_eq root M)
  have hp : (keyOf k' root).publicKey = (keyOf k root).publicKey := by
    simp only [keyOf, SecretKey.publicKey, h.S]
  simp only [attack, hs, hp]

/-- Hash families of the signer that simulate each other give the same game from the seeds. -/
theorem _root_.Bonsai.Sim.seedsGame_eq (h : Sim Hs Hs' k k') (unif : QueryImpl unifSpec m)
    (H : Hashes Id) (A : Adversary) :
    seedsGame unif H Hs' A k' = seedsGame unif H Hs A k := by
  simp only [seedsGame, h.xmssRoot_eq, h.attack_eq]

end Sim

/-- Key generation followed by the attack is the seed derivations followed by `seedsGame`. -/
theorem keyGen_bind_attack {m : Type → Type} [Monad m] [LawfulMonad m]
    (unif : QueryImpl unifSpec m) (H : Hashes Id) (Hs : Hashes m) (A : Adversary)
    (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    keyGen Hs K S mode >>= attack unif H Hs A = (do
      let s ← deriveSeeds Hs K mode
      seedsGame unif H Hs A { mode, S, skSeed := s.1, skPrf := s.2 }) := by
  simp [keyGen, seedsGame, keyOf]

end Bonsai.T6B
