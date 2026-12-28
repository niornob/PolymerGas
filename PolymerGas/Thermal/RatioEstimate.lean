import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PolymerGas.Thermal

theorem ratio_estimate {B y : ℝ} (hB : B ≤ Real.log (3 / 2)) (hy : 0 ≤ y) :
    0 < 2 - Real.exp B ∧ y * Real.exp B / (2 - Real.exp B) ≤ 3 * y := by
  have hexp : Real.exp B ≤ (3 : ℝ) / 2 := by
    calc
      Real.exp B ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr hB
      _ = (3 : ℝ) / 2 := Real.exp_log (by norm_num)
  have hden : 0 < 2 - Real.exp B := by linarith
  constructor
  · exact hden
  · apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg hy (show 0 ≤ (3 : ℝ) / 2 - Real.exp B by linarith)]

example {y : ℝ} (hy : 0 ≤ y) :
    0 < 2 - Real.exp 0 ∧ y * Real.exp 0 / (2 - Real.exp 0) ≤ 3 * y := by
  apply ratio_estimate (B := 0) (y := y) _ hy
  exact Real.log_nonneg (by norm_num)

end PolymerGas.Thermal
