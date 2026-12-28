import PolymerGas.Activity.Suppression
import PolymerGas.Activity.Projection

/-! The zero-cutoff tail controls the chosen small logarithm. The
large-family correction costs at most one more at the projection scale. -/

namespace PolymerGas.Activity
open Cluster
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {K : I → I → ℂ} {z : I → ℂ} {a : I → ℝ} {D L m : ℕ}

theorem Bounds.log_bound (h : Bounds K z a D L m) :
    ‖clusterLog K z‖ ≤ 2^(D+1)*(L:ℝ)^D*m := by
  obtain ⟨hs,hb⟩ := h.2.2.2.2.2 0
  simp only [Nat.cast_zero,neg_zero,Real.exp_zero,mul_one] at hb hs
  have hc (n : ℕ) : ‖logCoeff K z (n+1)‖ ≤ tailTerm K z a 0 n := by
    rw [logCoeff,connectedSum,norm_mul,norm_inv,Complex.norm_natCast,tailTerm,
      Finset.filter_true_of_mem (fun u _ => Finset.sum_nonneg fun i _ =>
        kp_nonneg K z a h.1 (u i))]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have ha : Summable (fun n => ‖logCoeff K z (n+1)‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hc
  rw [clusterLog,h.2.1.tsum_eq_zero_add,show logCoeff K z 0 = 0 by
    simp [logCoeff,connectedSum_zero],zero_add]
  exact (norm_tsum_le_tsum_norm ha).trans ((ha.tsum_le_tsum hc hs).trans hb)

theorem Bounds.corrected_bound (h : Bounds K z a D L m) {R : ℂ}
    (hr : ‖R‖ ≤ errorBound D m L) (hl : errorBound D m L ≤ 1 / 2) :
    ‖clusterLog K z + Complex.log (1 + R)‖ ≤ 2^(D+1)*(L:ℝ)^D*m + 1 := by
  have hs := hr.trans hl
  obtain ⟨_,_,hc,_⟩ := large_log hs
  exact (norm_add_le _ _).trans (add_le_add h.log_bound (hc.trans (by linarith)))

end
end PolymerGas.Activity
