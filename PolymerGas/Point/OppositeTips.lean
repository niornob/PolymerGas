import PolymerGas.Point.SquareGraph
import PolymerGas.Point.Known

/-! An incident plaquette is an endpoint of the dual edge even when a period identifies the two ends. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y z : Profile N 2 L} {b : Link 2 L}
    {a w : Vtx 2 L} {c d : Tile 2 L}

omit [NeZero L] in
theorem partner_incident (h : IsFace b.val c.val) :
    IsFace (partner c.val) (partner b.val) := by
  obtain ⟨i,t,ht⟩ := facet_form b c h
  have he := (face_duality c.val b.val i.val _).mp ⟨i.property,ht.symm⟩
  rw [← he.2]
  apply endpoint_face _ _ he.1
  cases t <;> simp

theorem dual_incident (N : ℕ) (h : IsFace b.val c.val) :
    IsFace ((dualCenter N L).symm c).val ((dualLink N L).symm b).val :=
  partner_incident h

theorem opposite_tips (N : ℕ) (h : IsFace b.val c.val) :
    c = dualCenter N L (tip ((dualLink N L).symm b) 0) ∨
    c = dualCenter N L (tip ((dualLink N L).symm b) 1) := by
  rcases tip_cases _ _ (dual_incident N h) with he | he
  · exact .inl ((dualCenter N L).symm_apply_eq.mp he)
  · exact .inr ((dualCenter N L).symm_apply_eq.mp he)

theorem inactive_tiles (hz : Propagates z) (hb : b ∉ z.links)
    (hc : IsFace b.val c.val) (hd : IsFace b.val d.val) :
    z.tile c = z.tile d := by
  have he := (square_endpoints hz _ _ _ (dual_incident N hc) (dual_incident N hd)).2
  simpa only [Equiv.apply_symm_apply] using he (by rwa [Equiv.apply_symm_apply])

end
end PolymerGas.Point
