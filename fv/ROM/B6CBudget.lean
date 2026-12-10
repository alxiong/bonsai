import ROM.B6CMain
import ROM.B6CCount
import ROM.B6CCharge

/-!
# B6-C: the budget of the experiment of the proof

The part `ChargeBound` of the simulation bound (`ROM/B6CMain.lean`), from the budgets of key
generation and of one signing query (`ROM/B6CCount.lean`) and the budget of the experiment
(`ROM/B6CCharge.lean`).

Plan: `fv/plans/stretch-b6.md` (in Lean: the proof of the simulation bound).

- `chargeBound`: for an adversary of cost `q` with `qs` signing queries, the experiment of the
  proof has weighted budget `q + 2^96 qs + 2^64` in BLAKE2b chaining values, and its honest
  BLAKE2s points are calls of F, H or G of the key.
-/

namespace ROM.B6C

/-- **The budget of the experiment of the proof.** -/
theorem chargeBound : ChargeBound := fun _ _ _ _ hA K S =>
  ⟨xExp_charge keyGen_charge sign_charge hA K S,
    xExp_good keyGen_good sign_good verify_good K S⟩

end ROM.B6C
