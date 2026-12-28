import PolymerGas.Thermal.ShortScale

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Filter Topology

theorem absorb_polynomial {C c : ℝ} (D : ℕ) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ L : ℕ in atTop, ∀ r : ℕ, L ≤ r →
      C * (L:ℝ)^D * Real.exp (-c*r) ≤ Real.exp (-(c/2)*r) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one D
    (Real.exp_pos (-(c/2))).le (Real.exp_lt_one_iff.mpr (by linarith))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with L hL
  intro r hr
  have hm : Real.exp (-(c/2)*r) ≤ Real.exp (-(c/2)) ^ L := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm (L:ℝ)]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hr) (by linarith)
  have hb : C * (L:ℝ)^D * Real.exp (-(c/2)*r) ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity))
      hC.le).trans hL.le
  calc
    _ = C * (L:ℝ)^D * Real.exp (-(c/2)*r) * Real.exp (-(c/2)*r) := by
      rw [mul_assoc (C * _),← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hb

end
end PolymerGas.Thermal
