import PolymerGas.Point.LiftFaces

/-! Period reduction keeps cell degrees, including after passage through the dual lattice. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {D L : ℕ} {p q : ℤ}

theorem lower_cell {a : Cell D L p} {b : Cell D 0 q}
    (h : IsFace a.val (reduceCell L b).val) :
    ∃ c : Cell D 0 p, IsFace c.val b.val ∧ reduceCell L c = a := by
  obtain ⟨c,hc,he⟩ := lift_lower h
  have hp : ((reduceCube L c).2.card : ℤ) = p := he.symm ▸ a.property
  exact ⟨⟨c,hp⟩,hc,Subtype.ext he⟩

theorem upper_cell {a : Cell D 0 p} {b : Cell D L q}
    (h : IsFace (reduceCell L a).val b.val) :
    ∃ c : Cell D 0 q, IsFace a.val c.val ∧ reduceCell L c = b := by
  obtain ⟨c,hc,he⟩ := lift_upper h
  have hp : ((reduceCube L c).2.card : ℤ) = q := he.symm ▸ b.property
  exact ⟨⟨c,hp⟩,hc,Subtype.ext he⟩

theorem dual_lower {w : Cube D L} {a : Cell D 0 p}
    (h : IsFace w (partner (reduceCell L a).val)) :
    ∃ u : Cube D 0, IsFace u (partner a.val) ∧ reduceCube L u = w := by
  apply lift_lower
  rw [reduce_partner]
  exact h

theorem dual_upper {w : Cube D 0} {a : Cell D L p}
    (h : IsFace (reduceCube L w) (partner a.val)) :
    ∃ c : Cell D 0 p, IsFace w (partner c.val) ∧ reduceCell L c = a := by
  obtain ⟨b,hb,he⟩ := lift_upper h
  have ha : reduceCube L (inversePartner b) = a.val := by
    rw [reduce_inverse,he,inverse_partner]
  have hp : ((reduceCube L (inversePartner b)).2.card : ℤ) = p := ha.symm ▸ a.property
  refine ⟨⟨inversePartner b,hp⟩,?_,Subtype.ext ha⟩
  change IsFace w (partner (inversePartner b))
  rwa [partner_inverse]

end
end PolymerGas.Point
