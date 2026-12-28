import PolymerGas.Point.SquareAdjacency
import PolymerGas.Point.SquareAnswers

/-! A common occupied site determines the edge answers and center labels around it. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y z : Profile N 2 L} {b : Link 2 L}
    {a w : Vtx 2 L} {c d : Tile 2 L}
variable {v k Δ : ℕ} {r i j : TorusSite 2 L} {s : Finset (Profile N 2 L)}

def SquareCommon (s : Finset (Profile N 2 L)) (i : TorusSite 2 L) :=
  (∀ x ∈ s, live x i) ∧ ∀ x ∈ s, ∀ y ∈ s, centerValue x i = centerValue y i

structure SquareAgreement (r : TorusSite 2 L) (s : Finset (Profile N 2 L)) : Prop where
  valid : ∀ x ∈ s, SquareRoot r x
  initial : ∀ x ∈ s, ∀ y ∈ s, centerValue x r = centerValue y r
  links : ¬ ∃ b, Varies (squareSurvey r) s b

theorem square_common_link (h : SquareAgreement r s) (hi : SquareCommon s i)
    {b : Link 2 L} (hm : (squareGraph L).meet i (.inr (.inl b)))
    (hx : x ∈ s) (hy : y ∈ s) : squareAnswer x b = squareAnswer y b := by
  by_contra hn
  refine h.links ⟨b,?_,x,hx,y,hy,hn⟩
  intro z hz
  by_cases he : Sum.inr (Sum.inl b) = i
  · subst i
    exact square_seen (h.valid z hz) (hi.1 z hz)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,query_neighbor _
      ((mem_footprint z i).mpr (hi.1 z hz)) hm he⟩

theorem square_common_vertex (h : SquareAgreement r s) (hi : SquareCommon s i)
    {a : Vtx 2 L} (hm : (squareGraph L).meet i (.inl a))
    (hx : x ∈ s) (hy : y ∈ s) : x.vertex a = y.vertex a := by
  rcases i with w | b | c
  · rcases vertices_meet w a (square_vertex_meet hm) with rfl | ⟨b,hw,ha⟩
    · exact hi.2 x hx y hy
    · exact square_cross_vertex (h.valid x hx).2 (h.valid y hy).2 hw ha
        (square_common_link h hi (.inl (endpoint_meet hw)) hx hy) (hi.2 x hx y hy)
  · have ha := vertex_edge a b (square_edge_meet ((squareGraph L).symm hm))
    exact square_label (square_common_link h hi ((squareGraph L).self _) hx hy) (hi.1 x hx) ha
  · exact (square_separate a c ((squareGraph L).symm hm)).elim

theorem square_common_tile (h : SquareAgreement r s) (hi : SquareCommon s i)
    (hm : (squareGraph L).meet i (.inr (.inr c)))
    (hx : x ∈ s) (hy : y ∈ s) : x.tile c = y.tile c := by
  rcases i with a | b | d
  · exact (square_separate a c hm).elim
  · have hc := tile_edge_face (square_edge_meet ((squareGraph L).symm hm))
    exact square_face_label (square_common_link h hi ((squareGraph L).self _) hx hy) (hi.1 x hx) hc
  · rcases tiles_touch hm with rfl | ⟨b,hd,hc⟩
    · exact hi.2 x hx y hy
    · exact square_cross_tile (h.valid x hx).2 (h.valid y hy).2 hd hc
        (square_common_link h hi (tile_endpoint hd) hx hy) (hi.2 x hx y hy)

end
end PolymerGas.Point
