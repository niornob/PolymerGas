import PolymerGas.Thermal.WindingScale

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Filter Topology

def logCut (D : ℕ) (c : ℝ) (L : ℕ) : ℕ :=
  ⌈(((D:ℝ)+2)/c) * Real.log L⌉₊

theorem logCut_spec (D L : ℕ) {c : ℝ} (hc : 0 < c) :
    ((D:ℝ)+2)*Real.log L ≤ c * logCut D c L := by
  calc
    _ = c * ((((D:ℝ)+2)/c) * Real.log L) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hc.le

theorem logCut_sublinear (D : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ => (logCut D c L : ℝ)/L) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn).const_mul
    (((D:ℝ)+2)/c)).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn)
  rw [mul_zero,zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun L => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hh := Real.log_nonneg hl
  change _ ≤ (((D:ℝ)+2)/c) * (Real.log L / L) + 1/L
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by positivity)

theorem logCut_fits (D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℕ in atTop, 2 * logCut D c L + 2 < L := by
  have ht := ((logCut_sublinear D hc).const_mul (2:ℝ)).add
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero,zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with L hL hl
  change 2 * ((logCut D c L:ℝ)/L) + 2/L < 1 at hL
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ (by positivity : (0:ℝ) < L),one_mul] at hL
  exact_mod_cast hL

end
end PolymerGas.Thermal
