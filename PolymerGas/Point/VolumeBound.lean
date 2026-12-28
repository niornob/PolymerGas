import PolymerGas.Point.RootTotal
import PolymerGas.Point.Arithmetic

/-! The large-activity sum with a single exponential decays with L, uniformly in the number of slices. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k n Δ : ℕ} [NeZero N] [NeZero L] {r : TorusSite D L}
    (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def fieldCost (γ : ℝ) (x : TorusField N D L) :=
  rootCost γ (vertexCount x) (linkCount x) (tileCount x)

theorem large_discount {γ : ℝ} (hg : 0 ≤ γ) (x : TorusField N D L) (hx : Large x) :
    ‖fieldWeight (torus (ZMod N) D L) β J K g f M x‖ * Real.exp (fieldCost γ x) ≤
      rootWeight β J K g f M γ x * Real.exp (-(L:ℝ)/8) := by
  have hh : (L:ℝ) ≤ 8 * ((linkCount x : ℝ) + tileCount x) := by exact_mod_cast hx
  have ha : (L:ℝ) / 8 ≤ fieldCost γ x := by
    unfold fieldCost rootCost
    linarith [mul_nonneg hg (Nat.cast_nonneg (α := ℝ) (vertexCount x))]
  have hf : 1 ≤ (1 + (linkCount x : ℝ) + tileCount x)^D :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (linkCount x),
      Nat.cast_nonneg (α := ℝ) (tileCount x)])
  rw [rootWeight,rootFactor,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (Real.exp_pos _).le hf) (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  change fieldCost γ x ≤ 2 * fieldCost γ x + _
  linarith

theorem point_large_bound (hd : (spatialGraph D L).DegreeLE Δ)
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N Δ D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1))
    (S : Finset (TorusField N D L)) (hS : ∀ x ∈ S, ∃ r, AtRoot r x) (hl : ∀ x ∈ S, Large x) :
    (∑ x ∈ S, ‖fieldWeight (torus (ZMod N) D L) β J K g f M x‖ *
      Real.exp (fieldCost (gamma (ratio N β B)) x)) ≤
    volumeTail D L (faceSum N Δ D (Real.exp (-β*A)))
      (edgeSum N Δ D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) := by
  have hr := point_roots β J K g f M hd hb ha hB hj hjb hk hg hf hs hs₀ h
  have ht := large_total hr S hS hl
  have hm := (tilt_range h.ratio.1 h.ratio.2).1
  refine (Finset.sum_le_sum (fun x hx =>
    large_discount β J K g f M hm.le x (hl x hx))).trans ?_
  rw [← Finset.sum_mul,volumeTail,mul_right_comm _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le

end
end PolymerGas.Point
