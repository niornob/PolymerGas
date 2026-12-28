import PolymerGas.Point.SmallLogBound

/-! Sum the rooted bounds over all sites to control the small logarithm on the volume scale. -/

namespace PolymerGas.Point
open Gas Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

omit [NeZero N] in
theorem rooted_total {w : TorusField N D L → ℝ} {S₁ S₂ S₃ : ℝ} (h : MovingRoots w S₁ S₂ S₃)
    (S : Finset (TorusField N D L)) (hr : ∀ x ∈ S, ∃ r, AtRoot r x) :
    (∑ x ∈ S, w x) ≤ (sitesPerCell D:ℝ) * (L:ℝ)^D * (S₁+S₂+S₃) := by
  rw [← Finset.sum_filter_add_sum_filter_not S Pure]
  refine (add_le_add (root_estimate_total h.1 _ (fun x hx => hr x (Finset.mem_filter.mp hx).1)
    (fun _ hx => (Finset.mem_filter.mp hx).2))
    (root_estimate_total h.2 _ (fun x hx => hr x (Finset.mem_filter.mp hx).1)
    (fun _ hx => (Finset.mem_filter.mp hx).2))).trans_eq ?_
  ring

theorem small_log_size (hd : 3 ≤ D) (hl : 16 ≤ L) {γ S₁ S₂ S₃ : ℝ}
    (ht : TestBound (doubleWeight β J K g f M γ) (fieldCost γ))
    (hr : MovingRoots (rootWeight β J K g f M γ) S₁ S₂ S₃) :
    ‖clusterLog pointKernel (smallWeight β J K g f M)‖ ≤
      (sitesPerCell D:ℝ) * (L:ℝ)^D * (S₁+S₂+S₃) := by
  refine (kp_log_bound _ _ _ (kernel_symmetric hd hl) kernel_norm
    (small_kp β J K g f M hd hl ht)).trans ?_
  let S := (Finset.univ : Finset (SmallLabel N D L)).image Subtype.val
  have hh : ∀ x ∈ S, ∃ r, AtRoot r x := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact y.property.1
  have hu := rooted_total hr S hh
  unfold S at hu
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h),weight_locations] at hu
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hu
  rw [small_weight_norm β J K g f M hd hl]
  exact le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))

end
end PolymerGas.Point
