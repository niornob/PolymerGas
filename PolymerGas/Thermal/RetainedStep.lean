import PolymerGas.Thermal.ShiftSplit
import PolymerGas.Thermal.ClockSplit
import PolymerGas.Thermal.ClearRegion
import PolymerGas.Thermal.RetainedSum
import PolymerGas.Thermal.FixedStep

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Pressure
variable {N p : ℕ} [NeZero N] {X : Cellular (ZMod N)}
    (u : HermitianData X p) (U : Finset (X.cell (p+1)))

theorem retained_x :
    Retained (quditSplit N U) (Hx X p (clearRegion u U).J (clearRegion u U).g) := by
  apply retained_hamiltonian _ _ _ _ U u.g
  · intro a ha
    refine ⟨_,(shift_outside U _ ?_).symm⟩
    intro b hb
    rw [Pi.smul_apply,star_exponent,clear_star u U ha b hb,smul_zero]
  · intro j hj
    refine ⟨_,(shift_outside U _ ?_).symm⟩
    intro b hb
    exact Pi.single_eq_of_ne (show b ≠ j from fun he => hj (he ▸ hb)) _

theorem retained_z :
    Retained (quditSplit N U) (Hz X p (clearRegion u U).K (clearRegion u U).f) := by
  apply retained_hamiltonian _ _ _ _ U u.f
  · intro c hc
    refine ⟨_,(clock_outside U _ ?_).symm⟩
    intro b hb
    rw [plaquette_exponent,clear_plaquette u U hc b hb]
  · intro j hj
    refine ⟨_,(clock_outside U _ ?_).symm⟩
    intro b hb
    exact Pi.single_eq_of_ne (show b ≠ j from fun he => hj (he ▸ hb)) _

theorem retained_step (t : ℝ) :
    Retained (quditSplit N U) (stepMatrix (clearRegion u U) t) := by
  have hz := retained_exp (retained_smul (-((t:ℂ)/2)) (retained_z u U))
  have hx := retained_exp (retained_smul (-(t:ℂ)) (retained_x u U))
  exact retained_mul (retained_mul hz hx) hz

theorem retained_power (t : ℝ) (m : ℕ) :
    ∃ T, outsideLift (quditSplit N U) T = stepMatrix (clearRegion u U) t ^ m :=
  retained_pow (retained_step u U t) m

end
end PolymerGas.Thermal
