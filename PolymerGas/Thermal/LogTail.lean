import PolymerGas.Thermal.WindingScale

namespace PolymerGas.Thermal

theorem log_test_bound {D L : ℕ} [NeZero L] {c : ℝ} (hc : 0 < c) {t : ℕ}
    (ht : ((D:ℝ)+2)*Real.log L ≤ c*t) :
    (L : ℝ) ^ (D + 1) * Real.exp (-c * ((t : ℝ) + 1)) ≤ 1 / (L : ℝ) := by
  have hL : 0 < (L:ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne L))
  have hexp : ((D:ℝ)+1)*Real.log L - c*((t:ℝ)+1) ≤ -Real.log L := by
    linarith only [ht,hc]
  calc
    (L : ℝ) ^ (D + 1) * Real.exp (-c * ((t : ℝ) + 1))
        = Real.exp (((D:ℝ)+1)*Real.log L - c*((t:ℝ)+1)) := by
          calc
            _ = Real.exp (Real.log (L:ℝ)) ^ (D+1) * Real.exp (-c*((t:ℝ)+1)) := by
              rw [Real.exp_log hL]
            _ = Real.exp (((D:ℝ)+1)*Real.log L - c*((t:ℝ)+1)) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]
              congr 1
              push_cast
              ring
    _ ≤ Real.exp (-Real.log L) := Real.exp_le_exp.mpr hexp
    _ = 1/(L:ℝ) := by
      rw [Real.exp_neg, Real.exp_log hL]
      simp [one_div]

end PolymerGas.Thermal
