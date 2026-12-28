import PolymerGas.Point.TorusDegree
import PolymerGas.Point.VolumeBound
import PolymerGas.Point.Temperature

/-! Rooted estimates and the large tail with the exact degree parameter of the infinite lattice. -/

namespace PolymerGas.Point
open Cubical Gas Filter
open scoped Classical
noncomputable section

variable {N D L v k f : ℕ} [NeZero L] [NeZero N] {r : TorusSite D L}

theorem lattice_root_count (s : Finset (Profile N D L)) (hs : ∀ x ∈ s, RootProfile r v k f x) :
    s.card ≤ rootCount N (spatialDegree D) v k f :=
  point_root_count (torus_degree D L) s hs

theorem lattice_cold_region (N : ℕ) [NeZero N] (hd : 3 ≤ D) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ β : ℝ in atTop, ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 ≤ s → s < ε →
      Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1) :=
  cold_region N hd (spatial_degree_pos (by omega)) ha hb

variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (g f : Link D L → ZMod N → ℂ) (M : ℕ) [NeZero M]

theorem lattice_point_roots
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) (r : TorusSite D L) :
    RootSums r (rootWeight β J K g f M (gamma (ratio N β B)))
      (uniformSum N D L (ratio N β B) (gamma (ratio N β B)))
      (faceSum N (spatialDegree D) D (Real.exp (-β*A)))
      (edgeSum N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :=
  point_roots β J K g f M (torus_degree D L) hb ha hB hj hjb hk hg hf hs hs₀ h r

theorem lattice_point_large_bound
    {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (hs₀ : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1))
    (S : Finset (TorusField N D L)) (hS : ∀ x ∈ S, ∃ r, AtRoot r x) (hl : ∀ x ∈ S, Large x) :
    (∑ x ∈ S, ‖fieldWeight (torus (ZMod N) D L) β J K g f M x‖ *
      Real.exp (fieldCost (gamma (ratio N β B)) x)) ≤
    volumeTail D L (faceSum N (spatialDegree D) D (Real.exp (-β*A)))
      (edgeSum N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :=
  point_large_bound β J K g f M (torus_degree D L) hb ha hB hj hjb hk hg hf hs hs₀ h S hS hl

end
end PolymerGas.Point
