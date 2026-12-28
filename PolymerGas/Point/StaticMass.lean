import PolymerGas.Point.ActiveRoots

/-! For empty source support the star and face costs incur no edge penalty. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k n Δ : ℕ} [NeZero N] [NeZero L] {r : TorusSite D L}
    (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

theorem static_mass (x : TorusField N D L) (hx : AtRoot r x)
    (he : linkCount x = 0)
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s) :
    ‖fieldWeight (torus (ZMod N) D L) β J K g f M x‖ ≤
      ratio N β B ^ vertexCount x * Real.exp (-β*A) ^ tileCount x := by
  have hh := class_bound (torus (ZMod N) D L) β J K g f (profileOf x).vertex
    (profileOf x).links (profileOf x).tile M {x}
    (by intro y hy; rw [Finset.mem_singleton.mp hy]; exact hx.legal)
    (by intro y hy; rw [Finset.mem_singleton.mp hy]; rfl)
    (by intro y hy; rw [Finset.mem_singleton.mp hy]; rfl)
    (by intro y hy; rw [Finset.mem_singleton.mp hy]; rfl)
    hb ha hB hj hjb hk hg hf hs (C := 2 * (D-1)) (torus_fan (N := N) (D := D) (L := L))
  unfold linkCount at he
  simpa only [Finset.sum_singleton,he,mul_zero,Nat.sub_zero,pow_zero,mul_one] using hh

theorem static_weight (x : TorusField N D L) (hx : AtRoot r x)
    (he : linkCount x = 0) (γ : ℝ)
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s) :
    rootWeight β J K g f M γ x ≤
      (ratio N β B * Real.exp (2*γ)) ^ vertexCount x *
        ((2:ℝ)^D * Real.exp 2 * Real.exp (-β*A)) ^ tileCount x := by
  have hq := (ratio_range (N := N) hb hB).1
  rw [rootWeight,he,rootFactor,factor_split,pow_zero,mul_one]
  refine (mul_le_mul (static_mass β J K g f M x hx he hb ha hB hj hjb hk hg hf hs)
    (mul_le_mul_of_nonneg_left (root_location D 0 (tileCount x)) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  simp only [zero_add,mul_pow]
  ring

end
end PolymerGas.Point
