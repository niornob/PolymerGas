import PolymerGas.Point.PointNonzero

/-! The zero cutoff in the absolute tail bounds the small cluster logarithm by the sum of doubled exponential weights. -/

namespace PolymerGas.Point
open Gas Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L]

theorem kp_log_bound {I : Type} [Fintype I] (K : I → I → ℂ) (z : I → ℂ) (a : I → ℝ)
    (hs : ∀ i j, K i j = K j i) (hb : ∀ i j, ‖1 + K i j‖ ≤ 1) (hk : KP K z a) :
    ‖clusterLog K z‖ ≤ ∑ i, ‖z i‖ * Real.exp (2 * a i) := by
  obtain ⟨_,hl,_,_,ht⟩ := kp_expansion K z a hs hb hk
  obtain ⟨hu,hv⟩ := ht 0
  simp only [neg_zero,Real.exp_zero,mul_one] at hv
  have hc (n : ℕ) : ‖logCoeff K z (n+1)‖ ≤ tailTerm K z a 0 n := by
    rw [logCoeff,connectedSum,norm_mul,norm_inv,Complex.norm_natCast,tailTerm,
      Finset.filter_true_of_mem (fun u _ => Finset.sum_nonneg fun i _ =>
        kp_nonneg K z a hk (u i))]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have ha : Summable (fun n => ‖logCoeff K z (n+1)‖) :=
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) hc
  rw [clusterLog,hl.tsum_eq_zero_add,show logCoeff K z 0 = 0 by
    simp [logCoeff,connectedSum_zero],zero_add]
  exact (norm_tsum_le_tsum_norm ha).trans ((ha.tsum_le_tsum hc hu).trans hv)

theorem root_estimate_total {P : TorusField N D L → Prop} {w : TorusField N D L → ℝ} {K : ℝ}
    (h : RootEstimate P w K) (S : Finset (TorusField N D L))
    (hr : ∀ x ∈ S, ∃ r, AtRoot r x) (hp : ∀ x ∈ S, P x) :
    (∑ x ∈ S, w x) ≤ (sitesPerCell D:ℝ) * (L:ℝ)^D * K := by
  have hm : ∀ x ∈ S, rootChoice x ∈ Finset.univ := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine (Finset.sum_le_sum (g := fun _ => K) ?_).trans_eq ?_
  · intro r _
    refine h (fun _ => r) _ ?_ (fun x hx => hp x (Finset.mem_filter.mp hx).1)
    intro x hx
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hx
    rw [← he,rootChoice,dif_pos (hr x hs)]
    exact (hr x hs).choose_spec
  · rw [Finset.sum_const,Finset.card_univ,site_card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]

end
end PolymerGas.Point
