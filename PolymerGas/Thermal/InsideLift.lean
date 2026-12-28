import PolymerGas.Thermal.OutsideTrace

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq B]
    (e : I ≃ A × B) (T : Matrix A A ℂ)

def insideLift := (T ⊗ₖ (1 : Matrix B B ℂ)).submatrix e e

theorem insideLift_ket (v : A → ℂ) (w : B → ℂ) :
    insideLift e T *ᵥ productKet e v w = productKet e (T *ᵥ v) w := by
  funext x
  change (∑ j, T (e x).1 (e j).1 * (if (e x).2 = (e j).2 then 1 else 0) *
    (v (e j).1 * w (e j).2)) = (∑ a, T (e x).1 a * v a) * w (e x).2
  rw [← e.symm.sum_comp (fun j => T (e x).1 (e j).1 *
    (if (e x).2 = (e j).2 then 1 else 0) * (v (e j).1 * w (e j).2)),
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  simp [mul_assoc]

end
end PolymerGas.Thermal
