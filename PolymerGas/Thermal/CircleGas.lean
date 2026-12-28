import PolymerGas.Thermal.ShortStep
import PolymerGas.Thermal.LightClusters

/-! A fixed time step on an arbitrary admissible partition. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Pressure Spacetime Cluster

variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (t : ℝ)

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

variable {M m : ℕ} [NeZero M] [NeZero m] (T : TimeBlocks M m)

def plainE (M : ℕ) [NeZero M] := rawElectricZ (p := k) (fun _ : ZMod M => t)
  (fun _ => t) (realJ u) u.f

def plainM (M : ℕ) [NeZero M] := rawMagneticZ h (fun _ : ZMod M => t)
  (fun _ => t) (realK u) u.g (k+2)

def circleGas := fullGas h (plainE u t M) (plainM h u t M) T

def circleWeights := smallWeights (plainE u t M) (plainM h u t M) T

omit [NeZero m] in
theorem plain_weights :
    wtE (gridV (plainSteps u t M)) = plainE u t M ∧
    (fun y => wtM (gridW (plainSteps u t M)) (unpair h y)) = plainM h u t M := by
  rw [plain_steps_eq]
  exact ⟨funext fun x => (grid_electric _ _ _ _ _ _ x).symm,
    funext fun y => (grid_magnetic h _ _ _ _ _ _ y).symm⟩

theorem plain_gas :
    Matrix.trace (stepMatrix u t ^ M) / gridFactor (plainSteps u t M) = circleGas h u t T := by
  have hw := plain_weights (M := M) h u t
  have hr := plain_regular u t M
  exact (plain_ratio u t M).trans ((normalized_rosters h _ _ T hr.1 hr.2).trans
    (congrArg₂ (fun z v => fullGas h z v T) hw.1 hw.2))

theorem circle_trace : Matrix.trace (stepMatrix u t ^ M) =
    degeneracy N D k * localFactor u t ^ M * circleGas h u t T := by
  have he := (div_eq_iff (gridFactor_ne _ (plain_regular u t M))).mp (plain_gas h u t T)
  rwa [mul_comm (circleGas h u t T),plain_factor] at he

variable {β ε Jmin s : ℝ} (hr : Extended N D (k+2) ε Jmin β s)
    (hJ : ∀ a, Jmin ≤ (u.J a).re) (hK : ∀ a, Jmin ≤ (u.K a).re)
    (hf : ∀ c, ∑ j, ‖u.f c j‖ ≤ s) (hg : ∀ c, ∑ j, ‖u.g c j‖ ≤ s)

include hr hJ hK hf hg in
theorem circle_stable
    (hd : Durations m (fun _ : ZMod M => t) β (duration ε Jmin))
    (hl : errorBound D m L ≤ 1/2) :
    let B := TimeBlocks.balanced M m hd.blocks
    Stable (pairKernel h (by omega) B N L) (circleWeights h u t B)
      (Sum.elim siteSize siteSize) D L m (circleGas h u t B) := by
  obtain ⟨he,hm⟩ := extended_control h _ _ (realJ u) (realK u)
    u.f u.g (by omega) hr hJ hK hf hg hd hd
  exact controlled_gas h (by omega) (plainE u t M) (plainM h u t M)
    hr.small.1 hr.small.2 he hm hl (by omega)

end
end PolymerGas.Thermal
