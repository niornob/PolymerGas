import PolymerGas.Point.Weighted
import PolymerGas.Point.Series

/-! Sum first over the face count, then the vertex count, then the positive number of active edges. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k n Δ : ℕ} [NeZero N] [NeZero L] {r : TorusSite D L}
    (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def AtRoot (r : TorusSite D L) (x : TorusField N D L) :=
  RootedField r (vertexCount x) (linkCount x) (tileCount x) x

def prefactor (N : ℕ) (η Q X : ℝ) := 2 * N * (1+η) / ((1-Q)*(1-X))
def activeSum (N : ℕ) (η Q X U : ℝ) := prefactor N η Q X * U / (1-U)

theorem varying_active_roots (R : ℕ → TorusSite D L) (hd : (spatialGraph D L).DegreeLE Δ) (S : Finset (TorusField N D L))
    (hS : ∀ x ∈ S, AtRoot (R (linkCount x + tileCount x)) x) (hactive : ∀ x ∈ S, 1 ≤ linkCount x)
    (γ : ℝ) {η T : ℝ} (he : 0 < η) (ht : (1+η)^Δ = T)
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s)
    (hQ : vertexRate (ratio N β B) γ T < 1)
    (hU : edgeRate N Δ D T η (edgePenalty D (Real.exp (β*s)-1) (Real.exp (-β*A))) < 1)
    (hX : faceRate N Δ D T (Real.exp (-β*A)) < 1) :
    (∑ x ∈ S, rootWeight β J K g f M γ x) ≤
      activeSum N η (vertexRate (ratio N β B) γ T) (faceRate N Δ D T (Real.exp (-β*A)))
        (edgeRate N Δ D T η (edgePenalty D (Real.exp (β*s)-1) (Real.exp (-β*A)))) := by
  have ht' : 0 < T := by rw [← ht]; positivity
  have hq := (ratio_range (N := N) hb hB).1
  have hu := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hb hs₀))
  refine three_rates S _ vertexCount linkCount tileCount (by unfold vertexRate; positivity)
    hQ (by unfold edgeRate edgePenalty; positivity) hU (by unfold faceRate; positivity)
    hX (C := 2 * N * (1+η)) (by positivity) hactive ?_
  intro v k n t htS hv hk' hn
  refine weighted_profile β J K g f M hd t (r := R (k+n)) ?_ γ he ht hb ha hB hj hjb hk hg hf hs hs₀
  intro x hx
  rw [← hv x hx,← hk' x hx,← hn x hx]
  have hr := hS x (htS hx)
  exact hr

theorem active_roots (hd : (spatialGraph D L).DegreeLE Δ) (S : Finset (TorusField N D L))
    (hS : ∀ x ∈ S, AtRoot r x) (hactive : ∀ x ∈ S, 1 ≤ linkCount x)
    (γ : ℝ) {η T : ℝ} (he : 0 < η) (ht : (1+η)^Δ = T)
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s)
    (hQ : vertexRate (ratio N β B) γ T < 1)
    (hU : edgeRate N Δ D T η (edgePenalty D (Real.exp (β*s)-1) (Real.exp (-β*A))) < 1)
    (hX : faceRate N Δ D T (Real.exp (-β*A)) < 1) :
    (∑ x ∈ S, rootWeight β J K g f M γ x) ≤
      activeSum N η (vertexRate (ratio N β B) γ T) (faceRate N Δ D T (Real.exp (-β*A)))
        (edgeRate N Δ D T η (edgePenalty D (Real.exp (β*s)-1) (Real.exp (-β*A)))) :=
  varying_active_roots β J K g f M (fun _ => r) hd S hS hactive γ he ht hb ha hB hj hjb hk hg hf hs hs₀
    hQ hU hX

end
end PolymerGas.Point
