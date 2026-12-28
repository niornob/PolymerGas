import PolymerGas.Point.SquareSurvey
import PolymerGas.Point.OppositeTips

/-! An active answer gives every incident label. An inactive answer propagates the known one. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y z : Profile N 2 L} {b : Link 2 L}
    {a w : Vtx 2 L} {c d : Tile 2 L}

theorem square_live (h : squareAnswer x b = squareAnswer y b) :
    b ∈ x.links ↔ b ∈ y.links := by
  by_cases hx : b ∈ x.links <;> by_cases hy : b ∈ y.links <;> simp_all [squareAnswer]

theorem square_label (h : squareAnswer x b = squareAnswer y b) (hx : b ∈ x.links)
    (ha : IsFace a.val b.val) : x.vertex a = y.vertex a := by
  have hy := (square_live h).mp hx
  simp only [squareAnswer,if_pos hx,if_pos hy,Option.some.injEq,Prod.mk.injEq] at h
  rcases tip_cases a b ha with rfl | rfl
  · exact h.1
  · exact h.2.1

theorem square_face_label (h : squareAnswer x b = squareAnswer y b) (hx : b ∈ x.links)
    (hc : IsFace b.val c.val) : x.tile c = y.tile c := by
  have hy := (square_live h).mp hx
  simp only [squareAnswer,if_pos hx,if_pos hy,Option.some.injEq,Prod.mk.injEq] at h
  rcases opposite_tips N hc with rfl | rfl
  · exact h.2.2.1
  · exact h.2.2.2

theorem square_cross_vertex (hx : Propagates x) (hy : Propagates y)
    (ha : IsFace a.val b.val) (hw : IsFace w.val b.val)
    (h : squareAnswer x b = squareAnswer y b) (he : x.vertex a = y.vertex a) :
    x.vertex w = y.vertex w := by
  by_cases hb : b ∈ x.links
  · exact square_label h hb hw
  · exact ((square_endpoints hx b w a hw ha).1 hb).trans
      (he.trans ((square_endpoints hy b a w ha hw).1 (mt (square_live h).mpr hb)))

theorem square_cross_tile (hx : Propagates x) (hy : Propagates y)
    (hc : IsFace b.val c.val) (hd : IsFace b.val d.val)
    (h : squareAnswer x b = squareAnswer y b) (he : x.tile c = y.tile c) :
    x.tile d = y.tile d := by
  by_cases hb : b ∈ x.links
  · exact square_face_label h hb hd
  · exact (inactive_tiles hx hb hd hc).trans
      (he.trans (inactive_tiles hy (mt (square_live h).mpr hb) hc hd))

end
end PolymerGas.Point
