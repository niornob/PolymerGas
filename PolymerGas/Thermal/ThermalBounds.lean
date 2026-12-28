import PolymerGas.Thermal.WindingLower

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Pressure

theorem real_coupling_bound {J C : ℝ} {z : ℂ} (hz : starRingEnd ℂ z = z)
    (hJ : 0 ≤ J) (ha : J ≤ z.re) (hb : z.re ≤ C) : ‖z‖ ≤ C := by
  conv_lhs => rw [← Complex.conj_eq_iff_re.mp hz]
  rwa [Complex.norm_real,Real.norm_of_nonneg (hJ.trans ha)]

variable {N D P : ℕ} [NeZero N] {ε J β s : ℝ}

theorem thermal_source_cap (h : Extended N D P ε J β s) :
    s ≤ (2 * duration ε J)⁻¹ := by
  have hp : 0 < 2 * duration ε J := mul_pos (by norm_num) h.duration_pos
  rw [← one_div,le_div_iff₀ hp,mul_comm]
  linarith [h.slice_small,Real.add_one_le_exp (2 * duration ε J * s)]

theorem source_components {f g : ZMod N → ℂ}
    (h : ∑ j, (‖g j‖ + ‖f j‖) ≤ s) :
    (∑ j, ‖f j‖) ≤ s ∧ (∑ j, ‖g j‖) ≤ s ∧
      (∑ j ∈ Finset.univ.erase 0, (‖g j‖ + ‖f j‖)) ≤ s := by
  refine ⟨le_trans ?_ h,le_trans ?_ h,le_trans ?_ h⟩
  · exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (norm_nonneg _)
  · exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (norm_nonneg _)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem coefficient_nontrivial (hN : 2 ≤ N) : Nontrivial (ZMod N) := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [ZMod.card]
  exact hN

end
end PolymerGas.Thermal
