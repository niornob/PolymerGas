import PolymerGas.Point.SmallData
import PolymerGas.Point.NearbySites

/-! Hits of primal or dual fillings yield occupied roots. In the dual case account for a unit shift at each end. -/

namespace PolymerGas.Point
open Gas Cubical Activity
open scoped Classical
noncomputable section

variable {N D L n : ℕ} [NeZero L] {x : TorusField N D L}

omit [NeZero L] in
theorem partner_span (c : Cube D L) (j : Fin D) : Span 1 (c.1 j) ((partner c).1 j) := by
  apply span_near
  simp only [partner]
  split
  · exact .inl rfl
  · exact .inr (.inr rfl)

theorem shared_span {a b : Cube D L} (h : SharedBox n a b) (j : Fin D) :
    Span (2*n+2) (b.1 j) (a.1 j) := by
  obtain ⟨B,hB,ha,hb⟩ := h
  exact hB j ▸ span_box hb ha j

theorem surface_hit (F : Fillings x) {c : Tile D L} (h : F.surface c ≠ 0) :
    ∃ b, current x b ≠ 0 ∧ InReach (extent x) (.inr (.inr c)) (.inr (.inl b)) := by
  obtain ⟨b,hb,hbox⟩ := F.atFace c h
  exact ⟨b,hb,fun j => (shared_span hbox j).mono (by omega)⟩

theorem primitive_hit (F : Fillings x) {b : Link D L} (h : F.primitive b ≠ 0) :
    ∃ c, magnetic x c ≠ 0 ∧ InReach (extent x) (.inr (.inl b)) (.inr (.inr c)) := by
  obtain ⟨c,hc,hbox⟩ := F.atEdge b h
  refine ⟨c,hc,fun j => ?_⟩
  exact (((partner_span b.val j).trans (shared_span hbox j)).trans
    (partner_span c.val j).symm).mono (by omega)

end
end PolymerGas.Point
