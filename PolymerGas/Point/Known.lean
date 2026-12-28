import PolymerGas.Point.Profile

/-! An active answer determines both endpoints. Otherwise the known label propagates across the edge. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k f Δ : ℕ} [NeZero L] {r : TorusSite D L} {z : Profile N D L}

omit [NeZero L] in
theorem answer_live {x y : Profile N D L} {b : Link D L} (h : linkAnswer x b = linkAnswer y b) :
    b ∈ x.links ↔ b ∈ y.links := by
  by_cases hx : b ∈ x.links <;> by_cases hy : b ∈ y.links <;>
    simp_all [linkAnswer]

omit [NeZero L] in
theorem answer_label {x y : Profile N D L} {b : Link D L} (h : linkAnswer x b = linkAnswer y b)
    (hx : b ∈ x.links) {a : Vtx D L} (ha : IsFace a.val b.val) : x.vertex a = y.vertex a := by
  have hy := (answer_live h).mp hx
  simp only [linkAnswer,if_pos hx,if_pos hy,Option.some.injEq,Prod.mk.injEq] at h
  rcases tip_cases a b ha with rfl | rfl
  · exact h.1
  · exact h.2

omit [NeZero L] in
theorem answer_flux {x y : Profile N D L} {c : Tile D L} (h : tileAnswer x c = tileAnswer y c) :
    x.tile c = y.tile c := by
  by_cases hx : x.tile c = 0 <;> by_cases hy : y.tile c = 0 <;> simp_all [tileAnswer]

theorem cross_edge {x y : Profile N D L} (hx : RootProfile r v k f x)
    (hy : RootProfile r v k f y) {a w : Vtx D L} {b : Link D L}
    (ha : IsFace a.val b.val) (hw : IsFace w.val b.val)
    (h : linkAnswer x b = linkAnswer y b) (he : x.vertex a = y.vertex a) :
    x.vertex w = y.vertex w := by
  by_cases hb : b ∈ x.links
  · exact answer_label h hb hw
  · exact (hx.propagate b hb w a hw ha).trans
      (he.trans (hy.propagate b (mt (answer_live h).mpr hb) a w ha hw))

omit [NeZero L] in
theorem endpoint_meet {a : Vtx D L} {b : Link D L} (ha : IsFace a.val b.val) :
    (spatialGraph D L).meet (.inl a) (.inr (.inl b)) :=
  ⟨.inl (.inr (.inl b)),ha,rfl⟩

end
end PolymerGas.Point
