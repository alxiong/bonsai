import ROM.B6CBudget
import ROM.B6CInvE
import ROM.B6CBad
import ROM.B6CDomS
import ROM.B6CDomB
import ROM.B6CDomH

/-!
# B6-C: the simulation bound and the release statements of the compression model

The simulation bound `Simulates` (`ROM/B6CSim.lean`), proven, and the release statements of the
compression model that follow from it.

Plan: `fv/plans/stretch-b6.md` (in Lean: the proof of the simulation bound).

- `domE`: the domination of the compression experiment by the eager game until the bad event,
  from its four classes of queries: uniform sampling and BLAKE2s (`ROM/B6CDomS.lean`), an honest
  BLAKE2b hash (`ROM/B6CDomH.lean`), and an adversary's BLAKE2b compression
  (`ROM/B6CDomB.lean`).
- `simulates`: **the simulation bound**, for both key modes: the compression advantage of an
  adversary of cost `q` with `qs` signing queries within the budget is at most the advantage of
  the simulated adversary in the idealized model plus `lossC q qs`.
- `custodyBoundC`, `regularBoundC`: **the release statements of the compression model**, the
  statements of `custody_release_shared_prf` and `regular_release_shared_prf` with `lossC` added
  to `η`.
-/

open OracleSpec OracleComp ENNReal

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression

/-- **The domination** of the compression experiment by the eager game until the bad event, for
every public seed. -/
theorem domE (S : Node) : DomE S := by
  intro t s hs hb Q
  rcases t with n | (p | x)
  · exact domE_unif S n s hs hb Q
  · cases p with
    | blake2s msg => exact domE_honS S msg s hs hb Q
    | blake2b msg => exact domE_honB S _ (fun _ h => by cases h) s hs hb Q
    | blake2bKey40 key msg => exact domE_honB S _ (fun _ h => by cases h) s hs hb Q
    | blake2bKey20 key msg => exact domE_honB S _ (fun _ h => by cases h) s hs hb Q
  · cases x with
    | blake2s x => exact domE_advS S x s hs hb Q
    | blake2b x => exact domE_advB S x s hs hb Q

/-- **The simulation bound.** For every compression adversary `A` of cost `q` with `qs` signing
queries within the budget, the compression advantage of `A` is at most the advantage of the
simulated adversary in the idealized model plus `lossC q qs`. -/
theorem simulates (mode : Mode) : Simulates mode :=
  simulates_of domE preservesInv_invE badBound chargeBound endI mode

/-- **Custody keys in the compression model.** -/
theorem custodyBoundC :
    Compression.CustodyBoundC (17 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 +
        lossC q qs :=
  custodyBoundC_of_simulates (simulates .custody)

/-- **Regular keys in the compression model.** -/
theorem regularBoundC :
    Compression.RegularBoundC (45 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 + lossC q qs :=
  regularBoundC_of_simulates (simulates .regular)

end ROM.B6C
