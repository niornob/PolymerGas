import PolymerGas.Pressure.FitShift
import PolymerGas.Cubical.Boundary

/-! The retained incidences are exactly the local incidences within each box,
and vanish between distinct boxes. -/

namespace PolymerGas.Pressure
open Cubical
open scoped Classical
noncomputable section

variable {d L l a : ℕ} [NeZero l]
variable {n m : ℤ} {b c : BoxIndex d L l} {x : Cell d l n} {y : Cell d l m}

theorem fit_face_one (h : x.val.1 ∈ boxPoints d l l 1 ∨ y.val.1 ∈ boxPoints d l l 1)
    (i : Fin d) :
    face (fitCell (b,x)).val i 1 = (fitCell (c,y)).val ↔
      b = c ∧ face x.val i 1 = y.val := by
  simp only [face,fitCell,Prod.ext_iff,fit_move h,and_assoc]

theorem fit_face_zero (i : Fin d) :
    face (fitCell (b,x)).val i 0 = (fitCell (c,y)).val ↔
      b = c ∧ face x.val i 0 = y.val := by
  have he : fitVertex b x.val.1 = fitVertex c y.val.1 ↔ b = c ∧ x.val.1 = y.val.1 :=
    ⟨fit_unique,fun ⟨e,f⟩ => by rw [e,f]⟩
  simp [face,fitCell,Prod.ext_iff,he,and_assoc]

theorem fit_entry (R : Type) [CommRing R]
    (h : x.val.1 ∈ boxPoints d l l 1 ∨ y.val.1 ∈ boxPoints d l l 1) :
    entry R (fitCell (c,y)).val (fitCell (b,x)).val =
      if b = c then entry R y.val x.val else 0 := by
  by_cases he : b = c
  · rw [if_pos he,entry,entry,diff,diff]
    apply Finset.sum_congr rfl
    intro i _
    simp only [fit_face_one h,fit_face_zero,he,true_and]
    rfl
  · rw [if_neg he,entry,diff]
    apply Finset.sum_eq_zero
    intro i _
    simp only [fit_face_one h,fit_face_zero,he,false_and,if_false,sub_self,mul_zero]

end
end PolymerGas.Pressure
