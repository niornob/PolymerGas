import PolymerGas.Gauge.OpenLaw

namespace PolymerGas.Gauge

variable {N : ℕ}

theorem conditional_nonneg (t : ℝ) (ht : 0 ≤ t) (x : ZMod N) (b : Bool) :
    0 ≤ conditional t x b := by
  by_cases hx : x = 0
  · cases b
    · simpa [conditional, hx, openProb] using (Real.exp_pos (-t)).le
    · simpa [conditional, hx] using (open_range t ht).1
  · cases b <;> simp [conditional, hx]

theorem conditional_total (t : ℝ) (x : ZMod N) :
    ∑ b, conditional t x b = 1 := by
  by_cases hx : x = 0
  · simp [conditional, hx]
  · simp [conditional, hx]

theorem closed_min (t : ℝ) (ht : 0 ≤ t) (x : ZMod N) :
    Real.exp (-t) ≤ conditional t x false := by
  by_cases hx : x = 0
  · simp [conditional, hx, openProb]
  · simp [conditional, hx]
    exact ht

end PolymerGas.Gauge
