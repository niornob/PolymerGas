import PolymerGas.Point.Uniform
import PolymerGas.Point.StaticMass

/-! The first rooted contribution is exponentially small in the volume at fixed temperature. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k n Δ : ℕ} [NeZero N] [NeZero L] {r : TorusSite D L}
    (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def uniformSum (N D L : ℕ) (q γ : ℝ) :=
  ((N-1 : ℕ) : ℝ) * (q * Real.exp (2*γ))^(L^D)

theorem uniform_roots (S : Finset (TorusField N D L)) (hS : ∀ x ∈ S, AtRoot r x)
    (he : ∀ x ∈ S, linkCount x = 0) (hv : ∀ x ∈ S, vertexCount x ≠ 0)
    (γ : ℝ) {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s) :
    (∑ x ∈ S, rootWeight β J K g f M γ x) ≤ uniformSum N D L (ratio N β B) γ := by
  let c := (ratio N β B * Real.exp (2*γ))^(L^D)
  have hc : 0 ≤ c := pow_nonneg (mul_nonneg (ratio_range hb hB).1 (Real.exp_pos _).le) _
  refine (Finset.sum_le_sum (g := fun _ => c) ?_).trans ?_
  · intro x hx
    have hh := static_weight β J K g f M x (hS x hx) (he x hx) γ hb ha hB hj hjb hk hg hf hs
    obtain ⟨hp,hq⟩ := uniform_counts (hS x hx) (he x hx) (hv x hx)
    rwa [hp,hq,pow_zero,mul_one] at hh
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (uniform_card S hS he hv)) hc

end
end PolymerGas.Point
