import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Two curves through the identity with the same derivative give asymptotically equal products. -/

namespace PolymerGas.Pressure
open Filter Topology NormedSpace
noncomputable section

variable {E : Type} [NormedRing E] [NormOneClass E] [NormedAlgebra ℝ E]

omit [NormedAlgebra ℝ E] in
theorem power_gap (x y : E) {B : ℝ} (hb : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (n : ℕ) :
    ‖x^n - y^n‖ ≤ n * ‖x-y‖ * B^n := by
  have hb₀ : 0 ≤ B := zero_le_one.trans hb
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := (norm_mul_le (x^n-y^n) x).trans
      (mul_le_mul ih hx (norm_nonneg _) (by positivity))
    have h₂ := (norm_mul_le (y^n) (x-y)).trans
      (mul_le_mul_of_nonneg_right ((norm_pow_le y n).trans
        ((pow_le_pow_left₀ (norm_nonneg _) hy n).trans (pow_le_pow_right₀ hb (Nat.le_succ n))))
        (norm_nonneg _))
    rw [show x^(n+1)-y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by
      rw [pow_succ,pow_succ,sub_mul,mul_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    rw [Nat.cast_succ,pow_succ]
    ring

omit [NormOneClass E] in
theorem step_slope {f : ℝ → E} {a : E} (hf : HasDerivAt f a 0) (h0 : f 0 = 1) :
    Tendsto (fun n : ℕ => (n:ℝ) • (f (n:ℝ)⁻¹ - 1)) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  simpa only [Function.comp_def,zero_add,h0,inv_inv] using
    (hasDerivAt_iff_tendsto_slope_zero.mp hf).comp ht

theorem step_bound {f : ℝ → E} {a : E} (hf : HasDerivAt f a 0) (h0 : f 0 = 1) :
    ∀ᶠ n : ℕ in atTop, ‖f (n:ℝ)⁻¹‖ ≤ Real.exp ((‖a‖+1) / n) := by
  filter_upwards [(step_slope hf h0).norm.eventually
    (gt_mem_nhds (show ‖a‖ < ‖a‖ + 1 by linarith)),eventually_gt_atTop 0] with n hx hn
  rw [norm_smul,Real.norm_natCast,mul_comm] at hx
  have hd := (le_div_iff₀ (show (0:ℝ) < n by positivity)).mpr hx.le
  have hu := norm_sub_norm_le (f (n:ℝ)⁻¹) 1
  rw [norm_one] at hu
  exact le_trans (by linarith : ‖f (n:ℝ)⁻¹‖ ≤ (‖a‖+1) / n + 1) (Real.add_one_le_exp _)

end
end PolymerGas.Pressure
