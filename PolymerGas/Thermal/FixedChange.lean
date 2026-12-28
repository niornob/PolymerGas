import PolymerGas.Cluster.Projection
import PolymerGas.Thermal.RatioEstimate

/-! Deleting small labels with a common mask, after conditioning on
any fixed large family. Normalize both terms by the unmasked small gas. -/

namespace PolymerGas.Thermal
open Cluster
noncomputable section

variable {P : Type} [Fintype P] (K : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)
    (w f : P → ℂ) (hs : ∀ x y, K x y = K y x) (hb : ∀ x y, ‖1 + K x y‖ ≤ 1)
    (hk : KP K z a) (hw : ∀ x, ‖w x‖ ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 1)

include hw in
theorem fixed_cost : changeCost (change z w) a f ≤ changeCost z a f := by
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (norm_nonneg _)
  rw [change,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw x)

include hs hb hk hw hf in
theorem fixed_difference {C D : ℝ} (hc : changeCost z a f ≤ C) (hc' : C ≤ 1)
    (hd : changeCost z a w ≤ D) :
    ‖(partition K (change z w) - partition K (change (change z f) w)) /
      partition K z‖ ≤ 2 * C * Real.exp D := by
  have hwk := kp_change K z a w hk hw
  have hn := (kp_expansion K _ _ hs hb hwk).2.2.2.1
  have he : change (change z f) w = change (change z w) f := by
    funext x
    simp only [change,mul_left_comm]
  have ha := (quantum_change K _ a f hs hb hwk hf).trans
    ((fixed_cost z a w f hw).trans hc)
  have hm : ‖partition K (change (change z w) f) / partition K (change z w) - 1‖ ≤
      2 * C := by
    rw [ratio_exp K _ a f hs hb hwk hf]
    exact (Complex.norm_exp_sub_one_le (ha.trans hc')).trans
      (mul_le_mul_of_nonneg_left ha (by norm_num))
  have hr : ‖partition K (change z w) / partition K z‖ ≤ Real.exp D :=
    (ratio_absolute K z a w hs hb hk hw).trans
      (Real.exp_le_exp.mpr ((absolute_change K z a w hs hb hk hw).2.trans hd))
  rw [he, norm_div, norm_sub_rev, ← norm_div]
  apply le_trans _ (mul_le_mul hm hr (norm_nonneg _) ((norm_nonneg _).trans hm))
  rw [← norm_mul, ← mul_div_assoc, sub_mul,div_mul_cancel₀ _ hn,one_mul]

theorem relative_lower {R : ℂ} {B : ℝ} (hR : ‖R‖ ≤ Real.exp B - 1) :
    2 - Real.exp B ≤ ‖1 + R‖ := by
  have ht := norm_sub_le (1 + R) R
  rw [add_sub_cancel_right,norm_one] at ht
  linarith

end
end PolymerGas.Thermal
