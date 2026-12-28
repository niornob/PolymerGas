import PolymerGas.Thermal.OutsideTrace

namespace PolymerGas.Thermal
open Quantum Matrix
open scoped Classical Kronecker
noncomputable section

theorem shift_outside {N : ℕ} [NeZero N] {I : Type} [Fintype I] [DecidableEq I]
    (U : Finset I) (a : I → ZMod N) (ha : ∀ i ∈ U, a i = 0) :
    shift a = outsideLift (quditSplit N U) (shift (quditSplit N U a).2) := by
  ext x y
  let e := quditSplit N U
  have hfirst : (e (y + a)).1 = (e y).1 := by
    funext i
    simp [e, quditSplit, ha i.1 i.2]
  have hsecond : (e (y + a)).2 = (e y).2 + (e a).2 := by
    funext i
    simp [e, quditSplit]
  have hxy : x = y + a ↔ (e x).1 = (e y).1 ∧ (e x).2 = (e y).2 + (e a).2 := by
    rw [← e.injective.eq_iff, Prod.ext_iff, hfirst, hsecond]
  simp only [shift, of_apply, outsideLift, submatrix_apply, kroneckerMap_apply,
    one_apply, hxy]
  split_ifs <;> simp_all [e]

end
end PolymerGas.Thermal
