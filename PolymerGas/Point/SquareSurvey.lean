import PolymerGas.Point.SquareGraph
import PolymerGas.Point.BudgetsRoot

/-! Only edges are queried. An active edge supplies both endpoint labels and both neighboring face labels. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y z : Profile N 2 L} {b : Link 2 L}
    {a w : Vtx 2 L} {c d : Tile 2 L}
variable {v k Δ : ℕ} {r i j : TorusSite 2 L} {s : Finset (Profile N 2 L)}

abbrev FourLabels (N : ℕ) := ZMod N × ZMod N × ZMod N × ZMod N

def squareAnswer (z : Profile N 2 L) (b : Link 2 L) : Option (FourLabels N) :=
  if b ∈ z.links then
    some (z.vertex (tip b 0), z.vertex (tip b 1),
      z.tile (dualCenter N L (tip ((dualLink N L).symm b) 0)),
      z.tile (dualCenter N L (tip ((dualLink N L).symm b) 1)))
  else none

def squareSurvey (r : TorusSite 2 L) : Survey (Profile N 2 L) (Link 2 L) (FourLabels N) :=
  ⟨fun z => Finset.univ.filter fun b =>
    Sum.inr (.inl b) ∈ queries (squareGraph L) r (footprint z),squareAnswer⟩

theorem square_seen (h : SquareRoot r z) (hb : b ∈ z.links) :
    b ∈ (squareSurvey r).pool z := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases reached_neighbor h.1 ((mem_footprint z (.inr (.inl b))).mpr hb) with he | ⟨j,hj,hm,hn⟩
  · exact Finset.mem_insert.mpr (.inl he)
  · exact query_neighbor _ hj hm hn

theorem square_successes (h : SquareRoot r z) :
    successes (squareSurvey r) z = z.links := by
  ext b
  rw [successes,Finset.mem_filter]
  change (_ ∧ squareAnswer z b ≠ none) ↔ _
  by_cases hb : b ∈ z.links
  · exact iff_of_true ⟨square_seen h hb,by simp [squareAnswer,hb]⟩ hb
  · simp [squareAnswer,hb]

theorem square_size (z : Profile N 2 L) : (footprint z).card = centers z + z.links.card := by
  rw [footprint_eq,Finset.card_disjSum,Finset.card_disjSum,centers]
  omega

theorem square_within (hd : (squareGraph L).DegreeLE Δ)
    (hs : ∀ x ∈ s, SquareRoot r x) (hv : ∀ x ∈ s, centers x = v)
    (hk : ∀ x ∈ s, x.links.card = k) :
    Within (squareSurvey r) s (Δ * (v+k) + 1) k := by
  intro x hx
  refine ⟨?_,(congrArg Finset.card (square_successes (hs x hx))).trans (hk x hx)⟩
  have hc := queries_card _ hd r (footprint x)
  rw [square_size,hv x hx,hk x hx] at hc
  exact (filter_pool (queries (squareGraph L) r (footprint x))
    (fun b : Link 2 L => Sum.inr (.inl b))
    (fun _ _ he => Sum.inl.inj (Sum.inr.inj he))).trans hc

end
end PolymerGas.Point
