import PolymerGas.Thermal.GoodCode
import PolymerGas.Thermal.Dressing
import PolymerGas.Thermal.PauliPhase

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

open ZMod

/-- Only the dual fillings can affect a clock reading. -/
theorem dressed_clock (v : (X).Col (((k+1:ℕ):ℤ)+1)) :
    (W) (clock v) = ∑ b, stdAddChar (-(dualRepair h t hL b ⬝ᵥ v)) •
      (clock v * magneticOutcome (X) (k+1) b) := by
  rw [dress,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [sectorRepair,repair_clock_phase,syndrome,← Finset.smul_sum,← Finset.mul_sum,← Finset.sum_mul,
    (P).electric_complete,one_mul,smul_mul_assoc]

/-- Only the primal fillings can affect a shift reading. -/
theorem dressed_shift (u : (X).Col (((k+1:ℕ):ℤ)+1)) :
    (W) (shift u) = ∑ a, stdAddChar (-(u ⬝ᵥ primalRepair t hL a)) •
      (shift u * electricOutcome (X) (k+1) a) := by
  rw [dress]
  apply Finset.sum_congr rfl
  intro a _
  simp only [sectorRepair,repair_shift_phase,syndrome,← Finset.smul_sum,← Finset.mul_sum,
    magnetic_complete,mul_one,smul_mul_assoc]

theorem dressed_clock_basis (v x : (X).Col (((k+1:ℕ):ℤ)+1)) :
    (W) (clock v) *ᵥ Pi.single x 1 =
      stdAddChar (-(dualRepair h t hL ((X).d (((k+1:ℕ):ℤ)+1) x) ⬝ᵥ v)) •
        (clock v *ᵥ Pi.single x 1) := by
  rw [dressed_clock,sum_mulVec]
  erw [Finset.sum_eq_single ((X).d (((k+1:ℕ):ℤ)+1) x)]
  · rw [smul_mulVec,← mulVec_mulVec,magnetic_basis,if_pos rfl]
  · intro b _ hb
    rw [smul_mulVec,← mulVec_mulVec,magnetic_basis,if_neg (Ne.symm hb),mulVec_zero,smul_zero]
  · simp

theorem dressed_shift_wave (u j : (X).Col (((k+1:ℕ):ℤ)+1)) :
    (W) (shift u) *ᵥ wave j =
      stdAddChar (-(u ⬝ᵥ primalRepair t hL (starLabel (X) (k+1) j))) •
        (shift u *ᵥ wave j) := by
  rw [dressed_shift,sum_mulVec]
  erw [Finset.sum_eq_single (starLabel (X) (k+1) j)]
  · rw [smul_mulVec,← mulVec_mulVec,electric_wave,if_pos rfl]
  · intro a _ ha
    rw [smul_mulVec,← mulVec_mulVec,electric_wave,if_neg (Ne.symm ha),mulVec_zero,smul_zero]
  · simp

end
end PolymerGas.Thermal
