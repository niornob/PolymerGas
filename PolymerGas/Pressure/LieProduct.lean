import PolymerGas.Pressure.PowerComparison
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Lie product formula at fixed volume. The two generators need not commute. -/

namespace PolymerGas.Pressure
open Filter Topology NormedSpace
noncomputable section

variable {E : Type} [NormedRing E] [NormOneClass E] [NormedAlgebra ℝ E]

theorem products_same_tangent {f g : ℝ → E} {a : E}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g a 0) (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) :
    Tendsto (fun n : ℕ => ‖f (n:ℝ)⁻¹ ^ n - g (n:ℝ)⁻¹ ^ n‖) atTop (𝓝 0) := by
  have he := ((step_slope hf hf₀).sub (step_slope hg hg₀)).norm.mul_const (Real.exp (‖a‖+1))
  simp only [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_natCast,sub_self,norm_zero,
    zero_mul] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [step_bound hf hf₀,step_bound hg hg₀,eventually_gt_atTop 0] with n hx hy hn
  have h := power_gap _ _ (Real.one_le_exp (by positivity)) hx hy n
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)] at h
  exact h

variable [CompleteSpace E]

theorem lie_product (x y : E) :
    Tendsto (fun n : ℕ => (exp ((n:ℝ)⁻¹ • x) * exp ((n:ℝ)⁻¹ • y))^n)
      atTop (𝓝 (exp (x+y))) := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
  have hd (z : E) : HasDerivAt (fun t : ℝ => exp (t • z)) z 0 := by
    simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const z (0:ℝ)
  have hp : HasDerivAt (fun t : ℝ => exp (t • x) * exp (t • y)) (x+y) 0 := by
    simpa only [Pi.mul_def,zero_smul,exp_zero,one_mul,mul_one] using (hd x).mul (hd y)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (products_same_tangent hp (hd (x+y)) (by simp) (by simp)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_inv_cancel₀ (show (n:ℝ) ≠ 0 by positivity),one_smul]

end
end PolymerGas.Pressure
