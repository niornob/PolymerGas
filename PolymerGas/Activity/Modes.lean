import PolymerGas.Gas.Local
import PolymerGas.Quantum.Weights

/-! The sign of a horizontal electric label is opposite to the source exponent.
Multiplication by a mode translates the coefficient vector. -/

namespace PolymerGas.Activity
open ZMod AddChar Quantum Gas
noncomputable section

variable {N : ℕ} [NeZero N]

theorem coeff_mean (v : ZMod N → ℂ) (e : ZMod N) :
    coeff v e = (N : ℂ)⁻¹ * ∑ x, stdAddChar (e * x) * v x := by
  have hr : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  rw [coeff, Fourier.transform_apply]
  simp only [mul_neg, neg_neg, mul_comm _ e]
  rw [div_eq_mul_inv, mul_right_comm, ← mul_inv, ← sq, hr]

theorem coeff_one (e : ZMod N) : coeff (fun _ => 1) e = delta e := by
  simp only [coeff_mean, mul_one, Fourier.delta, delta]

theorem coeff_modes_mul (g v : ZMod N → ℂ) (e : ZMod N) :
    coeff (fun x => modes g x * v x) e = ∑ j, g j * coeff v (e+j) := by
  simp only [coeff_mean, modes, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  rw [add_mul, map_add_eq_mul]
  ring

theorem coeff_modes (g : ZMod N → ℂ) (e : ZMod N) :
    coeff (modes g) e = g (-e) := by
  simpa [coeff_one, delta, add_eq_zero_iff_neg_eq, mul_ite] using
    coeff_modes_mul g (fun _ => 1) e

theorem coeff_mul_mass (g v : ZMod N → ℂ) (t : ℂ) :
    (∑ e, ‖coeff (fun x => t * modes g x * v x) e‖) ≤
      ‖t‖ * (∑ j, ‖g j‖) * ∑ e, ‖coeff v e‖ := by
  have ht (e : ZMod N) :
      coeff (fun x => t * modes g x * v x) e = t * ∑ j, g j * coeff v (e+j) := by
    rw [← coeff_modes_mul, coeff_mean, coeff_mean, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [ht, norm_mul, ← Finset.mul_sum]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans
    (Finset.sum_le_sum fun e _ => norm_sum_le Finset.univ (fun j => g j * coeff v (e+j))) ?_) (norm_nonneg t)
  rw [Finset.sum_comm, Finset.sum_mul]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  simp only [norm_mul, ← Finset.mul_sum]
  exact congrArg (‖g j‖ * ·) (Equiv.sum_comp (Equiv.addRight j) (fun e => ‖coeff v e‖))

theorem coeff_power (g : ZMod N → ℂ) (t : ℂ) (n : ℕ) :
    (∑ e, ‖coeff (fun x => (t * modes g x) ^ n) e‖) ≤
      (‖t‖ * ∑ j, ‖g j‖) ^ n := by
  induction n with
  | zero => simp [coeff_one, delta, apply_ite norm]
  | succ n ih =>
    simp only [pow_succ']
    exact (coeff_mul_mass g (fun x => (t * modes g x) ^ n) t).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

end
end PolymerGas.Activity
