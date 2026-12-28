import PolymerGas.Point.Reduction

/-! Lift a periodic face relation with either the face or its coface prescribed upstairs. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {D L : ℕ} {p q : ℤ}

theorem lift_lower {a : Cube D L} {b : Cube D 0}
    (h : IsFace a (reduceCube L b)) :
    ∃ c : Cube D 0, IsFace c b ∧ reduceCube L c = a := by
  let f := Int.castRingHom (ZMod L)
  let x : Vertex D 0 := fun j => if a.1 j = f (b.1 j) then b.1 j else b.1 j + 1
  refine ⟨(x,a.2),⟨h.1,fun j => ?_⟩,Prod.ext (funext fun j => ?_) rfl⟩
  · by_cases he : a.1 j = f (b.1 j)
    · exact .inl (if_pos he)
    · obtain ⟨hj,hj',_⟩ := (h.2 j).resolve_left he
      exact .inr ⟨hj,hj',if_neg he⟩
  · change f (x j) = a.1 j
    by_cases he : a.1 j = f (b.1 j)
    · exact (congrArg (fun y : ZMod 0 => f y) (if_pos he : x j = b.1 j)).trans he.symm
    · have he' : a.1 j = f (b.1 j) + 1 := ((h.2 j).resolve_left he).2.2
      unfold x
      rw [if_neg he]
      exact ((map_add f (b.1 j) 1).trans (congrArg (f (b.1 j) + ·) (map_one f))).trans he'.symm

theorem lift_upper {a : Cube D 0} {b : Cube D L}
    (h : IsFace (reduceCube L a) b) :
    ∃ c : Cube D 0, IsFace a c ∧ reduceCube L c = b := by
  let f := Int.castRingHom (ZMod L)
  let x : Vertex D 0 := fun j => if f (a.1 j) = b.1 j then a.1 j else a.1 j - 1
  refine ⟨(x,b.2),⟨h.1,fun j => ?_⟩,Prod.ext (funext fun j => ?_) rfl⟩
  · by_cases he : f (a.1 j) = b.1 j
    · exact .inl (if_pos he).symm
    · obtain ⟨hj,hj',_⟩ := (h.2 j).resolve_left he
      refine .inr ⟨hj,hj',?_⟩
      change a.1 j = x j + 1
      simp only [x, if_neg he, sub_add_cancel]
  · change f (x j) = b.1 j
    unfold x
    by_cases he : f (a.1 j) = b.1 j
    · rw [if_pos he]
      exact he
    · have he' : f (a.1 j) = b.1 j + 1 := ((h.2 j).resolve_left he).2.2
      rw [if_neg he]
      exact ((map_sub f (a.1 j) 1).trans
        (congrArg (f (a.1 j) - ·) (map_one f))).trans (sub_eq_of_eq_add he')

end
end PolymerGas.Point
