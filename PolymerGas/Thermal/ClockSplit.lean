import PolymerGas.Thermal.OutsideTrace

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

open Quantum

theorem clock_outside {N : ℕ} [NeZero N] {I : Type} [Fintype I] [DecidableEq I]
    (U : Finset I) (a : I → ZMod N) (ha : ∀ i ∈ U, a i = 0) :
    clock a = outsideLift (quditSplit N U) (clock (quditSplit N U a).2) := by
  ext x y
  let e := quditSplit N U
  have he : x = y ↔ (e x).1 = (e y).1 ∧ (e x).2 = (e y).2 :=
    e.injective.eq_iff.symm.trans Prod.ext_iff
  change clock a x y = (1 : Op N U) (e x).1 (e y).1 *
    clock (e a).2 (e x).2 (e y).2
  have hd : x ⬝ᵥ a = (e x).2 ⬝ᵥ (e a).2 := by
    unfold dotProduct
    rw [← Fintype.sum_subtype_add_sum_subtype (p := (· ∈ U)) (fun i => x i * a i)]
    rw [Finset.sum_eq_zero (fun (i : {i // i ∈ U}) _ => by
      rw [ha i.val i.property,mul_zero]),zero_add]
    rfl
  simp only [clock,diagonal_apply,one_apply,he,hd]
  split_ifs <;> simp_all

end
end PolymerGas.Thermal
