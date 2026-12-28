import PolymerGas.Point.FaceOnly
import PolymerGas.Point.StaticMass

/-! For pure face components use the rooted tree count, without paying for an edge query at every face. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k n Δ : ℕ} [NeZero N] [NeZero L] {r : TorusSite D L}
    (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def treeRate (Δ : ℕ) := max 1 (Real.exp 1 * Δ)
def pureRate (N Δ D : ℕ) (x : ℝ) :=
  (2:ℝ)^D * treeRate Δ * N * Real.exp 2 * x

omit [NeZero N] in
theorem pure_rate_bound {x : ℝ} (hx : 0 ≤ x) :
    Contact.growth N Δ * ((2:ℝ)^D * Real.exp 2 * x) ≤ pureRate N Δ D x := by
  have ht : 0 ≤ treeRate Δ := le_trans zero_le_one (le_max_left _ _)
  have he : Contact.growth N Δ ≤ N * treeRate Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1)) ht
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by unfold pureRate; ring)

theorem varying_face_roots (R : ℕ → TorusSite D L) (hd : (spatialGraph D L).DegreeLE Δ)
    (S : Finset (TorusField N D L)) (hS : ∀ x ∈ S, AtRoot (R (linkCount x + tileCount x)) x)
    (he : ∀ x ∈ S, linkCount x = 0) (hv : ∀ x ∈ S, vertexCount x = 0)
    (γ : ℝ) {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hY : pureRate N Δ D (Real.exp (-β*A)) < 1) :
    (∑ x ∈ S, rootWeight β J K g f M γ x) ≤
      pureRate N Δ D (Real.exp (-β*A)) / (1 - pureRate N Δ D (Real.exp (-β*A))) := by
  have ht : 0 ≤ treeRate Δ := le_trans zero_le_one (le_max_left _ _)
  have hy : 0 ≤ pureRate N Δ D (Real.exp (-β*A)) := by unfold pureRate; positivity
  refine (geometric_fibers S _ tileCount hy hY (C := 1) zero_le_one (a := 1)
    (fun x hx => tile_positive (hS x hx) (he x hx) (hv x hx)) ?_).trans_eq (by rw [pow_one,one_mul])
  intro n t hts hn
  let c := (2:ℝ)^D * Real.exp 2 * Real.exp (-β*A)
  refine (Finset.sum_le_sum (g := fun _ => c^n) ?_).trans ?_
  · intro x hx
    have hh := static_weight β J K g f M x (hS x (hts hx)) (he x (hts hx)) γ
      hb ha hB hj hjb hk hg hf hs
    rwa [hv x (hts hx),hn x hx,pow_zero,one_mul] at hh
  · rw [Finset.sum_const,nsmul_eq_mul,one_mul]
    have hr (x) (hx : x ∈ t) : AtRoot (R (0+n)) x := by
      have hh := hS x (hts hx)
      rw [he x (hts hx),hn x hx] at hh
      exact hh
    have hc := face_only_card hd t hr (fun x hx => he x (hts hx))
      (fun x hx => hv x (hts hx)) hn
    refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ c^n by unfold c; positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (Contact.growth_nonneg _ _) (by positivity))
      (pure_rate_bound (Real.exp_pos _).le) n

theorem face_roots (hd : (spatialGraph D L).DegreeLE Δ)
    (S : Finset (TorusField N D L)) (hS : ∀ x ∈ S, AtRoot r x)
    (he : ∀ x ∈ S, linkCount x = 0) (hv : ∀ x ∈ S, vertexCount x = 0)
    (γ : ℝ) {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hY : pureRate N Δ D (Real.exp (-β*A)) < 1) :
    (∑ x ∈ S, rootWeight β J K g f M γ x) ≤
      pureRate N Δ D (Real.exp (-β*A)) / (1 - pureRate N Δ D (Real.exp (-β*A))) :=
  varying_face_roots β J K g f M (fun _ => r) hd S hS he hv γ hb ha hB hj hjb hk hg hf hs hY

end
end PolymerGas.Point
