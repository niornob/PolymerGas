import PolymerGas.Point.Propagation

namespace PolymerGas.Point
open Cubical

variable {D L : ℕ}

theorem vertices_meet (a z : Cell D L 0)
    (h : (spatialGraph D L).meet (.inl a) (.inl z)) :
    a = z ∨ ∃ b : Cell D L ((0:ℤ)+1), IsFace a.val b.val ∧ IsFace z.val b.val := by
  obtain ⟨t, ha, hz⟩ := h
  rcases t with t | w
  · rcases t with v | e | c
    · exact Or.inl (ha.symm.trans hz)
    · exact Or.inr ⟨e, ha, hz⟩
    · exact False.elim ha
  · exact False.elim ha

theorem vertex_edge (a : Cell D L 0) (b : Cell D L ((0:ℤ)+1))
    (h : (spatialGraph D L).meet (.inl a) (.inr (.inl b))) : IsFace a.val b.val := by
  obtain ⟨t, ha, hb⟩ := h
  rcases t with t | w
  · rcases t with v | e | c
    · have hv : v = a := ha
      subst v
      exact hb
    · have he : e = b := hb
      subst e
      exact ha
    · exact False.elim ha
  · exact False.elim ha

theorem vertex_face (a : Cell D L 0) (c : Cell D L ((0:ℤ)+1+1)) :
    ¬ (spatialGraph D L).meet (.inl a) (.inr (.inr c)) := by
  rintro ⟨t, ha, hc⟩
  rcases t with t | w
  · rcases t with v | e | f
    · exact False.elim hc
    · exact False.elim hc
    · exact False.elim ha
  · exact False.elim ha

end PolymerGas.Point
