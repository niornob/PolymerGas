import PolymerGas.Thermal.TensorSupport

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum
open scoped Kronecker
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] (e : I ≃ A × B)

def insideHom : Matrix A A ℂ →+* Matrix I I ℂ where
  toFun := insideLift e
  map_zero' := by simp [insideLift]
  map_one' := by rw [insideLift,one_kronecker_one,submatrix_one_equiv]
  map_add' := by intro T S; rw [insideLift,add_kronecker,submatrix_add]; rfl
  map_mul' := by
    intro T S
    rw [insideLift,insideLift,insideLift,submatrix_mul_equiv,← mul_kronecker_mul,one_mul]

theorem insideHom_smul (z : ℂ) (T : Matrix A A ℂ) :
    insideHom e (z • T) = z • insideHom e T := by
  change insideLift e (z • T) = z • insideLift e T
  rw [insideLift,insideLift,smul_kronecker]
  rfl

theorem spectral_inside {N : ℕ} [NeZero N] (T : Matrix A A ℂ) (j : ZMod N) :
    spectral (insideLift e T) j = insideLift e (spectral T j) := by
  change spectral (insideHom e T) j = insideHom e (spectral T j)
  simp only [spectral,insideHom_smul,map_sum,map_pow]

theorem outcome_support {N : ℕ} [NeZero N] {S : Finset I} {U : Op N I}
    (hu : OnSites S U) (j : ZMod N) : OnSites S (spectral U j) := by
  obtain ⟨T,rfl⟩ := hu
  exact ⟨spectral T j,spectral_inside _ T j⟩

end
end PolymerGas.Thermal
