import PolymerGas.Point.TileMeet
import PolymerGas.Point.Known

/-! The only new contacts between distinct sites join tiles along a common edge. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {L : ℕ} {a : Vtx 2 L} {b : Link 2 L} {c d : Tile 2 L} {i : TorusSite 2 L}

theorem tile_edge_face (h : (spatialGraph 2 L).meet (.inr (.inr c)) (.inr (.inl b))) :
    IsFace b.val c.val := by
  obtain ⟨t,hc,hb⟩ := h
  rcases t with (v | e | f) | w
  · exact False.elim hc
  · exact False.elim hc
  · change f = c at hc
    subst f
    exact hb
  · exact False.elim hb

theorem tile_endpoint (h : IsFace b.val c.val) :
    (squareGraph L).meet (.inr (.inr c)) (.inr (.inl b)) :=
  .inl ⟨.inl (.inr (.inr c)),rfl,h⟩

theorem tiles_touch (h : (squareGraph L).meet (.inr (.inr c)) (.inr (.inr d))) :
    c = d ∨ ∃ b : Link 2 L, IsFace b.val c.val ∧ IsFace b.val d.val := by
  rcases h with h | ⟨u,v,b,he,hf,hu,hv⟩
  · exact .inl (tile_meet_eq c d h)
  · cases he
    cases hf
    exact .inr ⟨b,hu,hv⟩

theorem square_edge_meet (hm : (squareGraph L).meet i (.inr (.inl b))) :
    (spatialGraph 2 L).meet i (.inr (.inl b)) :=
  hm.resolve_right (by rintro ⟨_,_,_,_,h,_⟩; cases h)

theorem square_vertex_meet (hm : (squareGraph L).meet i (.inl a)) :
    (spatialGraph 2 L).meet i (.inl a) :=
  hm.resolve_right (by rintro ⟨_,_,_,_,h,_⟩; cases h)

end
end PolymerGas.Point
