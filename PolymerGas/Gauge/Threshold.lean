import PolymerGas.Gauge.Coupling

namespace PolymerGas.Gauge

theorem sd_identity (r : ℝ) (hr : 0 ≤ r) :
    openProb (Real.log (1+r)) = r / (1+r) := by
  have hd : 0 < 1+r := by linarith
  rw [openProb, Real.exp_neg, Real.exp_log hd]
  field_simp
  ring

theorem openProb_lt (t u : ℝ) : openProb t < openProb u ↔ t < u := by
  rw [openProb, openProb, sub_lt_sub_iff_left, Real.exp_lt_exp, neg_lt_neg_iff]

theorem below_sd (t r : ℝ) (hr : 0 ≤ r) :
    openProb t < r / (1+r) ↔ t < Real.log (1+r) := by
  rw [← sd_identity r hr, openProb_lt]

theorem above_sd (t r : ℝ) (hr : 0 ≤ r) :
    r / (1+r) < openProb t ↔ Real.log (1+r) < t := by
  rw [← sd_identity r hr, openProb_lt]

end PolymerGas.Gauge
