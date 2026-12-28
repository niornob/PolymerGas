import PolymerGas.Pressure.ClusterContinuity

/-! At fixed volume the diagonal KP terms alone give uniform summability in the sources.
The sharper volume estimates for the pressure still use the rooted counts. -/

namespace PolymerGas.Pressure
open Cluster
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] (K : P → P → ℂ) (a : P → ℝ)

theorem diagonal_mass (z : P → ℂ) (he : ∀ i, K i i = -1) (hk : KP K z a) :
    ∑ i, ‖z i‖ * Real.exp (2 * a i) ≤ ∑ i, a i := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := (Finset.single_le_sum (f := fun j => ‖K i j‖ * ‖z j‖ * Real.exp (2 * a j))
    (fun j _ => by positivity) (Finset.mem_univ i)).trans (hk i)
  simpa only [he i,norm_neg,norm_one,one_mul] using hi

theorem kp_continuous {E : Type} [TopologicalSpace E] {U : Set E} (z : E → P → ℂ)
    (hz : ∀ i, ContinuousOn (fun s => z s i) U)
    {δ : ℝ} (hd : 0 < δ) (ha : ∀ i, δ ≤ a i)
    (hs : ∀ i j, K i j = K j i) (hb : ∀ i j, ‖1 + K i j‖ ≤ 1) (he : ∀ i, K i i = -1)
    (hk : ∀ s ∈ U, KP K (z s) a) :
    ContinuousOn (fun s => clusterLog K (z s)) U := by
  refine cluster_continuous K a z hz hd ha
    (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hd.le.trans (ha i))) ?_
  intro s hm b
  have ht := (kp_expansion K (z s) a hs hb (hk s hm)).2.2.2.2 b
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right
    (diagonal_mass K a (z s) he (hk s hm)) (Real.exp_pos _).le)⟩

end
end PolymerGas.Pressure
