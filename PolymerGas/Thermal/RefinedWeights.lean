import PolymerGas.Thermal.GridWeights
import PolymerGas.Thermal.RefinedTime
import PolymerGas.Thermal.RegularGrid
import PolymerGas.Activity.ExtendedControl

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Pressure

variable {N D L k q m n : ℕ} [NeZero N] [NeZero L] [NeZero m]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (β : ℝ) (n : ℕ)

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

def fineSteps := unmarked (X) (k+1) u.J u.K u.g u.f (↑(β/((n+1:ℕ):ℝ))) n

def refinedE := rawElectricZ (p := k) (zTime (β/((n+1:ℕ):ℝ)) n)
  (xTime (β/((n+1:ℕ):ℝ)) n) (fun a => (u.J a).re) u.f

def refinedM := rawMagneticZ h (zTime (β/((n+1:ℕ):ℝ)) n)
  (xTime (β/((n+1:ℕ):ℝ)) n) (fun a => (u.K a).re) u.g (k+2)

omit [NeZero m] in
theorem fine_steps_eq : fineSteps u β n =
    steps (k := k) (zTime (β/((n+1:ℕ):ℝ)) n) (xTime (β/((n+1:ℕ):ℝ)) n)
      (fun a => (u.J a).re) (fun a => (u.K a).re) u.f u.g := by
  funext i
  rw [fineSteps,unmarked_steps,steps]
  simp only [fun a => Complex.conj_eq_iff_re.mp (u.realJ a),
    fun a => Complex.conj_eq_iff_re.mp (u.realK a)]

omit [NeZero m] in
theorem refined_weights :
    wtE (gridV (fineSteps u β n)) = refinedE u β n ∧
    (fun y => wtM (gridW (fineSteps u β n)) (unpair h y)) = refinedM h u β n := by
  rw [fine_steps_eq]
  exact ⟨funext fun x => (grid_electric _ _ _ _ _ _ x).symm,
    funext fun y => (grid_magnetic h _ _ _ _ _ _ y).symm⟩

variable {ε Jmin s : ℝ} (hr : Extended N D (k+2) ε Jmin β s)
    (hJ : ∀ a, Jmin ≤ (u.J a).re) (hK : ∀ a, Jmin ≤ (u.K a).re)
    (hf : ∀ c, ∑ j, ‖u.f c j‖ ≤ s) (hg : ∀ c, ∑ j, ‖u.g c j‖ ≤ s)
    (hm : m = ⌊β/duration ε Jmin⌋₊) (hn : m ≤ n+1)

include hr hJ hK hf hg hm hn in
theorem refined_control :
    let T := TimeBlocks.balanced (n+2) m (by omega)
    Control (G) T false k (refinedE u β n) (N*ε) ∧
    Control (H) T true q (refinedM h u β n) (N*ε) := by
  obtain ⟨ht,hu⟩ := refined_durations hr.duration_pos hr.cold hm hn
  exact extended_control h _ _ _ _ _ _ (by omega) hr hJ hK hf hg ht hu

end
end PolymerGas.Thermal
