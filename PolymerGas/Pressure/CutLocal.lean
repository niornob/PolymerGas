import PolymerGas.Pressure.CutPoints
import PolymerGas.Cubical.Closure

/-! Moving at most one step from a retained interaction never leaves its box.
The same statement covers faces, cofaces and the seam of the large torus. -/

namespace PolymerGas.Pressure
open Cubical
open scoped Classical
noncomputable section

variable {d L l a : ℕ}

theorem axis_neighbor (k : Fin (L/l)) (i : Fin (l-2*1)) {x : ZMod L}
    (h : x = axisMap L l 1 (k,i) ∨ x = axisMap L l 1 (k,i) + 1 ∨
      x + 1 = axisMap L l 1 (k,i)) :
    ∃ j : Fin (l-2*0), axisMap L l 0 (k,j) = x := by
  have := i.isLt
  rcases h with rfl | rfl | h
  · exact ⟨⟨1+i.val,by omega⟩,by simp [axisMap]⟩
  · refine ⟨⟨1+i.val+1,by omega⟩,?_⟩
    simp [axisMap,add_assoc]
  · refine ⟨⟨i.val,by omega⟩,?_⟩
    apply add_right_cancel (b := (1 : ZMod L))
    rw [h]
    simp [axisMap,add_assoc,add_comm]

theorem box_neighbor {k : BoxIndex d L l} {i : LocalIndex d l 1} {x : Vertex d L}
    (h : ∀ t, x t = boxPoint k i t ∨ x t = boxPoint k i t + 1 ∨ x t + 1 = boxPoint k i t) :
    ∃ j : LocalIndex d l 0, boxPoint k j = x := by
  choose j hj using fun t => axis_neighbor (k t) (i t) (x := x t) (h t)
  exact ⟨j,funext hj⟩

theorem face_box {R : Type} [CommRing R] {b c : Cube d L}
    (h : entry R b c ≠ 0) {k : BoxIndex d L l} {i : LocalIndex d l 1}
    (hc : boxPoint k i = c.1) :
    ∃ j : LocalIndex d l 0, boxPoint k j = b.1 := by
  apply box_neighbor (i := i)
  intro t
  rw [hc]
  exact ((entry_face h).2 t).imp_right fun ht => Or.inl ht.2.2

theorem coface_box {R : Type} [CommRing R] {b c : Cube d L}
    (h : entry R b c ≠ 0) {k : BoxIndex d L l} {i : LocalIndex d l 1}
    (hb : boxPoint k i = b.1) :
    ∃ j : LocalIndex d l 0, boxPoint k j = c.1 := by
  apply box_neighbor (i := i)
  intro t
  rw [hb]
  exact ((entry_face h).2 t).imp Eq.symm fun ht => Or.inr ht.2.2.symm

end
end PolymerGas.Pressure
