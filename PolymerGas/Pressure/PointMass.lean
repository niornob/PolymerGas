import PolymerGas.Pressure.PointLimit

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster Gas Cubical Point
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

theorem point_total_mass (hd : 3 ≤ D) (hl : 16 ≤ L) {γ S₁ S₂ S₃ : ℝ}
    (hr : MovingRoots (rootWeight β J K g f M γ) S₁ S₂ S₃) :
    (∑ i, ‖smallWeight β J K g f M i‖ * Real.exp (2 * smallCost γ i)) ≤
      (sitesPerCell D:ℝ) * (L:ℝ)^D * (S₁+S₂+S₃) := by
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

theorem point_volume_mass
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1))
    (hu : uniformSum N D L (ratio N β B) (gamma (ratio N β B)) ≤ 1) (hl : 16 ≤ L) :
    (∑ i, ‖smallWeight β J K g f M i‖ * Real.exp (2 * smallCost (gamma (ratio N β B)) i)) ≤
      smallCostPerCell N D β A B s * (L:ℝ)^D := by
  have hr := moving_roots β J K g f M hb ha hB hj hjb hk hg hf hs hs₀ h
  refine (point_total_mass β J K g f M h.dimension hl hr).trans ?_
  unfold smallCostPerCell
  rw [mul_right_comm _ ((L:ℝ)^D)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hu le_rfl) le_rfl) (by positivity)) (by positivity)

end
end PolymerGas.Pressure
