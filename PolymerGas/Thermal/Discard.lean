import PolymerGas.Thermal.Circuit
import PolymerGas.Thermal.ProductDensity

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

open scoped MatrixOrder ComplexOrder
variable {J K B : Type} [Fintype J] [Fintype K] [Fintype B]
    [DecidableEq B] (e : J ≃ K × B)

/-- Partial trace in the output configuration basis. -/
def discard (Z : Matrix J J ℂ) : Matrix K K ℂ :=
  ∑ b : B, Z.submatrix (fun i => e.symm (i,b)) (fun i => e.symm (i,b))

theorem discard_trace (T : Matrix K K ℂ) (Z : Matrix J J ℂ) :
    trace (T * discard e Z) = trace (insideLift e T * Z) := by
  rw [discard,Finset.mul_sum,Matrix.trace_sum]
  simp only [trace,diag_apply,mul_apply,submatrix_apply,insideLift,kroneckerMap_apply,one_apply]
  rw [Finset.sum_comm,← e.symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  simp

theorem discard_density [DecidableEq K] {Z : Matrix J J ℂ} (hz : Density Z) :
    Density (discard e Z) := by
  refine ⟨?_,?_⟩
  · exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun b _ =>
      (hz.1.submatrix (fun i => e.symm (i,b))).nonneg)
  · have ht := discard_trace e 1 Z
    rw [one_mul,insideLift,one_kronecker_one,submatrix_one_equiv,one_mul,hz.2] at ht
    exact ht

theorem pull_trace (U : Matrix J J ℂ) (T : Matrix K K ℂ) (Z : Matrix J J ℂ) :
    trace (T * discard e (U * Z * Uᴴ)) = trace (pull e U T * Z) := by
  rw [discard_trace,pull,← Matrix.mul_assoc,trace_mul_comm _ Uᴴ]
  simp only [Matrix.mul_assoc]

end
end PolymerGas.Thermal
