import PolymerGas.Activity.Stable

/-! Truncate by total retained size, keeping the ordered-tuple convention
and multiplicities of the analytic cluster expansion. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Cluster

variable {I : Type} [Fintype I] (K : I → I → ℂ) (z : I → ℂ) (a : I → ℝ)
    (b : ℕ)

def lightCoeff (n : ℕ) :=
  ((n+1).factorial : ℂ)⁻¹ *
    ∑ u : Fin (n+1) → I with ∑ i, a (u i) < (b:ℝ), connectedWeight K z u

def lightLog := ∑' n, lightCoeff K z a b n

theorem light_remainder (n : ℕ) :
    ‖logCoeff K z (n+1) - lightCoeff K z a b n‖ ≤ tailTerm K z a b n := by
  let P := fun u : Fin (n+1) → I => ∑ i, a (u i) < (b:ℝ)
  have he := Finset.sum_filter_add_sum_filter_not Finset.univ P (connectedWeight K z)
  rw [logCoeff,connectedSum,lightCoeff,← mul_sub,← he]
  unfold P
  rw [add_sub_cancel_left,norm_mul,norm_inv,Complex.norm_natCast,tailTerm]
  simp only [not_lt]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

variable {D L m : ℕ} (h : Bounds K z a D L m)

include h in
theorem light_error :
    Summable (lightCoeff K z a b) ∧
    ‖clusterLog K z - lightLog K z a b‖ ≤ 2^(D+1)*(L:ℝ)^D*m*Real.exp (-(b:ℝ)) := by
  obtain ⟨hs,hb⟩ := h.2.2.2.2.2 b
  have ha : Summable (fun n => ‖logCoeff K z (n+1) - lightCoeff K z a b n‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (light_remainder K z a b)
  have hc := (summable_nat_add_iff 1).mpr h.2.1
  have hl : Summable (lightCoeff K z a b) := by
    convert hc.sub ha.of_norm using 1
    funext n
    simp
  refine ⟨hl,?_⟩
  rw [clusterLog,lightLog,h.2.1.tsum_eq_zero_add,
    show logCoeff K z 0 = 0 by simp [logCoeff,connectedSum_zero],zero_add,← hc.tsum_sub hl]
  exact (norm_tsum_le_tsum_norm ha).trans ((ha.tsum_le_tsum (light_remainder K z a b) hs).trans hb)

theorem log_light (hL : errorBound D m L ≤ 1 / 2) (Z : ℂ) (hz : Stable K z a D L m Z) :
    ∃ e : ℂ, Complex.exp (lightLog K z a b + e) = Z ∧
      ‖e‖ ≤ 2^(D+1)*(L:ℝ)^D*m*Real.exp (-(b:ℝ)) + 2 * errorBound D m L := by
  obtain ⟨R,hr,_,_,he,_⟩ := hz.2.2
  have hc := (large_log (hr.trans hL)).2.2.1
  refine ⟨(clusterLog K z - lightLog K z a b) + Complex.log (1+R),?_,
    (norm_add_le _ _).trans (add_le_add (light_error K z a b hz.1).2
      (hc.trans (mul_le_mul_of_nonneg_left hr (by norm_num))))⟩
  rw [← add_assoc,add_sub_cancel,he]

end
end PolymerGas.Thermal
