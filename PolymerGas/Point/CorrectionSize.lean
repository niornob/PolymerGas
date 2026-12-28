import PolymerGas.Point.PointNonzero
import PolymerGas.Point.SmallLogSize

/-! The logarithmic correction costs at most one once the large-family allowance is small. -/

namespace PolymerGas.Point
open Gas Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def smallCostPerCell (N D : ℕ) (β A B s : ℝ) :=
  (sitesPerCell D:ℝ) * (1 + faceSum N (spatialDegree D) D (Real.exp (-β*A)) +
    edgeSum N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1))

theorem correction_size {γ ε : ℝ} (hc : Certified β J K g f M γ ε) :
    ‖Complex.log (1 + pointRemainder β J K g f M)‖ ≤ 1 := by
  have ht := hc.2.2.2
  have hr := ht.2.1.trans (ht.2.2.1.trans hc.2.1)
  exact ht.2.2.2.2.2.1.trans (by linarith)

theorem reduced_point_size
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1))
    (hu : uniformSum N D L (ratio N β B) (gamma (ratio N β B)) ≤ 1)
    {ε : ℝ} (hc : Certified β J K g f M (gamma (ratio N β B)) ε) :
    ‖reducedPointLog β J K g f M‖ ≤ (smallCostPerCell N D β A B s + 1) * (L:ℝ)^D := by
  have hr := moving_roots β J K g f M hb ha hB hj hjb hk hg hf hs hs₀ h
  have hv := small_log_size β J K g f M h.dimension hc.1 hc.2.2.1 hr
  have hl : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  rw [add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add (hv.trans ?_)
    ((correction_size β J K g f M hc).trans (one_le_pow₀ hl)))
  unfold smallCostPerCell
  rw [mul_right_comm _ ((L:ℝ)^D)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hu le_rfl) le_rfl) (by positivity)) (by positivity)

end
end PolymerGas.Point
