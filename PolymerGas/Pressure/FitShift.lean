import PolymerGas.Pressure.FitMargin

/-! The unit translation on a retained base can be carried through the tiling
in either direction. The two directions correspond to faces and cofaces. -/

namespace PolymerGas.Pressure
open Cubical
open scoped Classical
noncomputable section

variable {d L l a : ℕ} [NeZero L] [NeZero l]

omit [NeZero L] in
theorem fit_succ (k : BoxIndex d L l) (x : Vertex d l) (i : Fin d)
    (hi : (x i).val + 1 < l) :
    fitVertex k (x + Pi.single i 1) = fitVertex k x + Pi.single i 1 := by
  have he : x i + 1 = ((↑((x i).val+1) : ZMod l)) := by simp
  have hv : (x i + 1).val = (x i).val + 1 := by
    rw [he,ZMod.val_natCast_of_lt hi]
  funext j
  by_cases h : j = i
  · subst j
    simp [fitVertex,boxPoint,axisMap,hv,add_assoc]
  · simp [fitVertex,boxPoint,axisMap,h]

omit [NeZero L] in
theorem fit_pred (k : BoxIndex d L l) (x : Vertex d l) (i : Fin d)
    (hi : 0 < (x i).val) :
    fitVertex k (x - Pi.single i 1) = fitVertex k x - Pi.single i 1 := by
  have he : (x i - 1).val = (x i).val - 1 := by
    have hc : x i - 1 = (↑((x i).val-1) : ZMod l) := by
      rw [Nat.cast_sub hi,Nat.cast_one,ZMod.natCast_zmod_val]
    rw [hc,ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt (x i).val_lt)]
  rw [eq_sub_iff_add_eq,← fit_succ,sub_add_cancel]
  simp only [Pi.sub_apply,Pi.single_eq_same,he]
  have := (x i).val_lt
  omega

omit [NeZero L] in
theorem fit_move {b c : BoxIndex d L l} {x y : Vertex d l}
    (h : x ∈ boxPoints d l l 1 ∨ y ∈ boxPoints d l l 1) (i : Fin d) :
    fitVertex b x + Pi.single i 1 = fitVertex c y ↔
      b = c ∧ x + Pi.single i 1 = y := by
  have eqv (x y : Vertex d l) : fitVertex b x = fitVertex c y ↔ b = c ∧ x = y :=
    ⟨fit_unique,fun ⟨e,f⟩ => by rw [e,f]⟩
  rcases h with hx | hy
  · rw [← fit_succ b x i (margin_bounds hx i).2,eqv]
  · rw [← eq_sub_iff_add_eq,← fit_pred c y i (margin_bounds hy i).1,eqv,eq_sub_iff_add_eq]

end
end PolymerGas.Pressure
