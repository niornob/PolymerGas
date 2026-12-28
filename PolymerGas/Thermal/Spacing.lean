import PolymerGas.Thermal.LogCut

namespace PolymerGas.Thermal
open Filter Topology

theorem spacing_eventually (b : ℕ) (r : ℕ → ℕ)
    (hr : Tendsto (fun L : ℕ => (r L : ℝ) / L) atTop (𝓝 0)) :
    ∀ᶠ L : ℕ in atTop, b * (2 * r L + 1) ≤ L := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := (hr.const_mul (2 * (b : ℝ))).add
    ((tendsto_const_nhds (x := (b : ℝ))).div_atTop hn)
  rw [mul_zero, zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with L hL hLpos
  have heq : ((b * (2 * r L + 1) : ℕ) : ℝ) / L =
      2 * (b : ℝ) * ((r L : ℝ) / L) + (b : ℝ) / L := by
    push_cast
    field_simp
  have hreal : ((b * (2 * r L + 1) : ℕ) : ℝ) / L < 1 := by
    rw [heq]
    exact hL
  have hlt : ((b * (2 * r L + 1) : ℕ) : ℝ) < L := by
    rwa [div_lt_iff₀ (by exact_mod_cast hLpos : (0 : ℝ) < L), one_mul] at hreal
  exact_mod_cast hlt.le

end PolymerGas.Thermal
