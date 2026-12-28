import PolymerGas.Thermal.InsideAlgebra

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]

theorem split_pair_trace (e : I ≃ A × B) (T P : Matrix A A ℂ)
    (U S : Matrix B B ℂ) {ρ : Matrix I I ℂ}
    (he : ρ = (P ⊗ₖ S).submatrix e e) (ht : trace ρ = 1) :
    trace (insideLift e T * outsideLift e U * ρ) =
      trace (insideLift e T * ρ) * trace (outsideLift e U * ρ) := by
  rw [he] at ht ⊢
  rw [insideLift, outsideLift, submatrix_mul_equiv, ← mul_kronecker_mul,
    submatrix_mul_equiv, ← mul_kronecker_mul, trace_split, trace_kronecker]
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, trace_split, trace_kronecker]
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, trace_split, trace_kronecker]
  rw [trace_split, trace_kronecker] at ht
  simp only [Matrix.one_mul, Matrix.mul_one]
  calc
    (T * P).trace * (U * S).trace =
        (T * P).trace * (U * S).trace * (P.trace * S.trace) := by rw [ht,mul_one]
    _ = (T * P).trace * S.trace * (P.trace * (U * S).trace) := by ring

end
end PolymerGas.Thermal
