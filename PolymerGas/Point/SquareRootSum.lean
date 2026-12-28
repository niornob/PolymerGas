import PolymerGas.Point.SquareCounting
import PolymerGas.Point.SquareTorus

/-! The two-dimensional rooted estimate for every connected profile. Zero weights need no propagation hypothesis. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L]
    (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (g f : Link 2 L → ZMod N → ℂ) (M : ℕ) [NeZero M]

def SquareAt (r : TorusSite 2 L) (x : Profile N 2 L) :=
  (squareGraph L).Rooted r (footprint x)

theorem square_root_sum {r : TorusSite 2 L} (S : Finset (Profile N 2 L))
    (hS : ∀ z ∈ S, SquareAt r z) {B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, 0 ≤ K c) (hkb : ∀ c, K c ≤ B)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    (∑ z ∈ S, squareRootWeight β J K g f M (gamma (ratio N β B)) z) ≤
      uniformSum N 2 L (ratio N β B) (gamma (ratio N β B)) +
      squareSum N squareDegree (ratio N β B) (Real.exp (β*s)-1) := by
  let T := S.filter fun z => squareWeight β J K g f M z ≠ 0
  have ht (z) (hz : z ∈ T) : SquareRoot r z := by
    obtain ⟨hu,hw⟩ := Finset.mem_filter.mp hz
    exact ⟨hS z hu,square_propagates β J K g f M z hw⟩
  have he : (∑ z ∈ T, squareRootWeight β J K g f M (gamma (ratio N β B)) z) =
      ∑ z ∈ S, squareRootWeight β J K g f M (gamma (ratio N β B)) z := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro z hz hn
    have hw : squareWeight β J K g f M z = 0 := by
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨hz,hne⟩)
    simp [squareRootWeight,hw]
  rw [← he,← Finset.sum_filter_add_sum_filter_not T (fun z => z.links = ∅)]
  refine add_le_add (square_static_sum β J K g f M _
    (fun z hz => ht z (Finset.mem_filter.mp hz).1) (fun _ hz => (Finset.mem_filter.mp hz).2)
    _ hb hB hj hjb hk hkb hg hf hs) ?_
  exact square_active_sum β J K g f M (square_count_bound (square_torus_degree L)) _
    (fun z hz => ht z (Finset.mem_filter.mp hz).1)
    (fun _ hz => Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hz).2))
    hb hB hj hjb hk hkb hg hf hs h

end
end PolymerGas.Point
