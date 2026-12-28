import PolymerGas.Thermal.OutsideTrace

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (e : I ≃ A × B) (U : Matrix I I ℂ)

/-- Insert a fixed outside vector and evaluate at one outside coordinate. -/
def localBlock (w : B → ℂ) (b : B) : Matrix A A ℂ :=
  Matrix.of fun i j => ∑ k, U (e.symm (i,b)) (e.symm (j,k)) * w k

theorem localBlock_apply (v : A → ℂ) (w : B → ℂ) (b : B) (i : A) :
    (localBlock e U w b *ᵥ v) i = (U *ᵥ productKet e v w) (e.symm (i,b)) := by
  simp only [mulVec,dotProduct,localBlock,of_apply]
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [productKet,Equiv.apply_symm_apply]
  ring

theorem localBlock_eigen (v : A → ℂ) (w : B → ℂ) (b : B) (hb : w b = 1)
    (z : ℂ) (hz : U *ᵥ productKet e v w = z • productKet e v w) :
    localBlock e U w b *ᵥ v = z • v := by
  funext i
  rw [localBlock_apply,hz,Pi.smul_apply,productKet,Equiv.apply_symm_apply,hb,mul_one]
  rfl

end
end PolymerGas.Thermal
