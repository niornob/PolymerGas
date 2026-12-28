import PolymerGas.Thermal.BandLift

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section

variable {M m : ℕ} [NeZero M] [NeZero m] (π : ZMod M →+* ZMod m)
    (h : M = 2*m)

def sheet (M : ℕ) (i : Bool) (x : ZMod m) : ZMod M :=
  if i then (x.val : ZMod M) + m else x.val

omit [NeZero M] in
theorem sheet_projects (i : Bool) (x : ZMod m) : π (sheet M i x) = x := by
  cases i <;> simp [sheet]

omit [NeZero M] in
include h in
theorem sheet_value (i : Bool) (x : ZMod m) :
    (sheet M i x).val = x.val + if i then m else 0 := by
  have hx := x.val_lt
  cases i
  · simp only [sheet,Bool.false_eq_true,if_false,add_zero]
    exact ZMod.val_natCast_of_lt (by omega)
  · simp only [sheet,if_true,← Nat.cast_add]
    exact ZMod.val_natCast_of_lt (by omega)

include h in
theorem sheets_bijective :
    Function.Bijective (fun p : Bool × ZMod m => sheet M p.1 p.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [ZMod.card,h]⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hv := congrArg ZMod.val (show sheet M i x = sheet M j y from he)
  rw [sheet_value h,sheet_value h] at hv
  have hx := x.val_lt
  have hy := y.val_lt
  have hi : i = j := by cases i <;> cases j <;> simp_all; omega
  have heq : x.val = y.val := by subst j; omega
  exact Prod.ext hi (by simpa using congrArg (fun n : ℕ => (n : ZMod m)) heq)

include h in
theorem two_sheets (x : ZMod M) : ∃! i, sheet M i (π x) = x := by
  obtain ⟨⟨i,y⟩,hy⟩ := (sheets_bijective h).2 x
  change sheet M i y = x at hy
  have hp : π x = y := by rw [← hy,sheet_projects]
  rw [hp]
  refine ⟨i,hy,fun j hj => ?_⟩
  exact congrArg Prod.fst ((sheets_bijective h).1 (show sheet M (j,y).1 (j,y).2 =
    sheet M (i,y).1 (i,y).2 from hj.trans hy.symm))

end
end PolymerGas.Thermal
