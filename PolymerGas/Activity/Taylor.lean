import PolymerGas.Activity.Modes

/-! The zeroth Taylor term is removed before the triangle inequality. -/

namespace PolymerGas.Activity
open ZMod Quantum Gas Filter Topology
noncomputable section

variable {N : ℕ} [NeZero N] (g : ZMod N → ℂ) (t : ℂ)

theorem coeff_series (e : ZMod N) :
    HasSum (fun n : ℕ => coeff (fun x => (t * modes g x) ^ n) e / n.factorial)
      (coeff (Vpar t g) e) := by
  have he (x : ZMod N) := NormedSpace.expSeries_div_hasSum_exp (t * modes g x)
  simp only [← Complex.exp_eq_exp_ℂ] at he
  have h := (hasSum_sum (s := Finset.univ) (fun x _ =>
    (he x).mul_left (stdAddChar (e * x)))).mul_left (N : ℂ)⁻¹
  simp only [coeff_mean, Vpar, mul_div_assoc, Finset.sum_div] at *
  exact h

theorem coeff_tail (e : ZMod N) :
    HasSum (fun n : ℕ =>
      coeff (fun x => (t * modes g x) ^ (n+1)) e / (n+1).factorial)
      (coeff (Vpar t g) e - delta e) := by
  simpa [coeff_one] using (hasSum_nat_add_iff' 1).mpr (coeff_series g t e)

/-- An ℓ¹ estimate in the coefficient basis, also for complex time. -/
theorem coeff_error :
    (∑ e, ‖coeff (Vpar t g) e - delta e‖) ≤ Real.exp (‖t‖ * ∑ j, ‖g j‖) - 1 := by
  let a := ‖t‖ * ∑ j, ‖g j‖
  have h : HasSum (fun n : ℕ => a ^ (n+1) / (n+1).factorial) (Real.exp a - 1) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp a)
  refine le_of_tendsto_of_tendsto
    (tendsto_finset_sum Finset.univ (fun e _ => (coeff_tail g t e).tendsto_sum_nat.norm))
    h.tendsto_sum_nat (Eventually.of_forall fun m => ?_)
  refine (Finset.sum_le_sum (fun e _ => norm_sum_le _ _)).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro n _
  simp only [norm_div, Complex.norm_natCast, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (coeff_power g t (n+1)) (by positivity)

theorem horizontal_error :
    ‖coeff (Vpar t g) 0 - 1‖ +
      ∑ e ∈ Finset.univ.erase (0 : ZMod N), ‖coeff (Vpar t g) e‖ ≤
      Real.exp (‖t‖ * ∑ j, ‖g j‖) - 1 := by
  refine le_trans (le_of_eq ?_) (coeff_error g t)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))]
  congr 1
  · simp [delta]
  · refine Finset.sum_congr rfl fun e he => ?_
    simp [delta, (Finset.mem_erase.mp he).1]

end
end PolymerGas.Activity
