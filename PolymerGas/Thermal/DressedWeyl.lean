import PolymerGas.Thermal.GoodCode
import PolymerGas.Thermal.LogicalSector
import PolymerGas.Thermal.DressProduct

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Duality Matrix
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D) (t : ℕ) (hL : 2*t+2 < L)
local notation "X" => torus (ZMod N) D L
local notation "Z" => dual (ZMod N) D L
local notation "P" => Point.gridPair N D L (k+1) (q+1) (by omega)
local notation "R" => sectorRepair (N := N) h t hL
local notation "W" => dress (X) (k+1) (R)
local notation "C" => LinearMap.ker (Cellular.boundary (X) ((k+1:ℕ):ℤ))
local notation "F" => LinearMap.ker (Dual.boundary (Z) (((k+1:ℕ):ℤ)+1))

theorem sector_unitary : UnitaryRepairs (X) (k+1) (R) :=
  fun _ _ => repair_unitary (X) (k+1) _ _

theorem wilson_respects (ν : C) :
    RespectsSectors (X) (k+1) (R) (wilson (X) (k+1) ν.val) := by
  intro a b
  rw [sectorRepair,wilson,repair_clock_phase]
  change _ * _ = _ * _
  rw [smul_mul_assoc,mul_smul_comm,(clock_sector (k+1) ν.val ν.property a b).eq]

theorem thooft_respects (μ : F) :
    RespectsSectors (X) (k+1) (R) (thooft (k+1) (Z) μ.val) := by
  intro a b
  rw [sectorRepair,thooft,repair_shift_phase]
  change _ * _ = _ * _
  rw [smul_mul_assoc,mul_smul_comm,
    (shift_sector (k+1) _ (dual_exponent_closed (k+1) (Z) μ) a b).eq]

/-- The phase is unchanged on the whole space, even in sectors
containing components too large to fill. -/
theorem dressed_mixed (ν : C) (μ : F) :
    (W) (thooft (k+1) (Z) μ.val) * (W) (wilson (X) (k+1) ν.val) =
      ZMod.stdAddChar (-((-1 : ZMod N) ^ (k+1+1) *
        (Z).intersection (((k+1:ℕ):ℤ)+1) μ.val ν.val)) •
      ((W) (wilson (X) (k+1) ν.val) * (W) (thooft (k+1) (Z) μ.val)) :=
  dress_exchange (P) (R) _ _ (sector_unitary h t hL) (thooft_respects h t hL μ)
    (wilson_respects h t hL ν) _ (mixed (k+1) (Z) ν.val μ.val)

end
end PolymerGas.Thermal
