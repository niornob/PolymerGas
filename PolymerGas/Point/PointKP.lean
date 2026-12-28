import PolymerGas.Point.PointInteractions
import PolymerGas.Cluster.Multiplier

/-! The point-charge Kotecký–Preiss estimate is uniform over the number of slices, the couplings and the sources. -/

namespace PolymerGas.Point
open Gas Cubical Filter
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]

def TestBound (w cost : TorusField N D L → ℝ) : Prop :=
  ∀ a, (∃ r, AtRoot r a) → ∀ S : Finset (TorusField N D L),
    (∀ x ∈ S, ∃ r, AtRoot r x) → (∀ x ∈ S, ¬ Large x) →
    (∑ x ∈ S, ‖pairFactor a x - 1‖ * w x) ≤ cost a

theorem point_kp {β A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ) (g f : Link D L → ZMod N → ℂ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, A ≤ K c)
    (_ : ∀ b, g b 0 = 0) (_ : ∀ b, f b 0 = 0)
    (_ : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s),
    TestBound (doubleWeight β J K g f M (gamma (ratio N β B))) (fieldCost (gamma (ratio N β B))) := by
  filter_upwards [eventually_cost h,eventually_ge_atTop 16] with L hc hL
  intro _ M _ J K g f hj hjb hk hg hf hs a ha' S hr hl
  exact (point_interactions β J K g f M hb ha hB hj hjb hk hg hf hs hs₀ h hL ha' S hr hl).trans
    (hc (vertexCount a) (linkCount a) (tileCount a))

theorem pair_norm (a x : TorusField N D L) : ‖pairFactor a x‖ ≤ 1 := by
  unfold pairFactor
  split
  · exact interaction_norm _
  · simp

theorem family_test {w cost : TorusField N D L → ℝ} (h : TestBound w cost)
    (hw : ∀ x, 0 ≤ w x) (A S : Finset (TorusField N D L))
    (ha : ∀ a ∈ A, ∃ r, AtRoot r a) (hr : ∀ x ∈ S, ∃ r, AtRoot r x)
    (hl : ∀ x ∈ S, ¬ Large x) :
    (∑ x ∈ S, ‖1 - ∏ a ∈ A, pairFactor a x‖ * w x) ≤ ∑ a ∈ A, cost a := by
  refine (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right
    (Cluster.multiplier_change A (fun a => pairFactor a x) (fun a => pair_norm a x)) (hw x))).trans ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun a hx => ?_)
  simpa only [norm_sub_rev (pairFactor a _) 1] using h a (ha a hx) S hr hl

end
end PolymerGas.Point
