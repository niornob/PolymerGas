import PolymerGas.Activity.Horizontal
import PolymerGas.Activity.Vertical

namespace PolymerGas.Activity
open Gas Quantum
noncomputable section

variable {N : ℕ} [NeZero N]

theorem slab_zero_factor (t J : ℂ) :
    coeff (Vperp t J : ZMod N → ℂ) 0 = Complex.exp (t * J) / N := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  rw [coeff_mean]
  simp [Vperp, delta, Finset.sum_add_distrib]
  field_simp [hN]
  ring

omit [NeZero N] in
theorem slice_zero_factor (t J : ℂ) :
    Wpar t J (0 : ZMod N) = Complex.exp (t * J) := by
  simp [Wpar, delta]

theorem source_zero_factor (p : ℕ) (g : ZMod N → ℂ) (t : ℂ) :
    Wperp p t g 0 = coeff (Vpar t g) 0 := by
  rw [Wperp_coeff]
  simp

end
end PolymerGas.Activity
