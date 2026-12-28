import PolymerGas.Duality.FourierBasis
import PolymerGas.Duality.SignedLabels
import PolymerGas.Duality.TransposeWeyl

/-! Local X and Z exchange for arbitrary products of powers. -/
namespace PolymerGas.Duality
open Matrix ZMod AddChar Quantum
noncomputable section

variable {N : ℕ} [NeZero N] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) (p q : ℕ)

def operatorMap (N : ℕ) [NeZero N] : Op N I →ₗ[ℂ] Op N J :=
  (fourierBasis (rowLabels e q N)).exchange (p+q)

theorem rows_clock (x : I → ZMod N) :
    fourierRows (rowLabels e q N) * clock x =
      shift (labels e q x) * fourierRows (rowLabels e q N) := by
  ext i j
  rw [clock, Matrix.mul_diagonal, Matrix.mul_apply]
  have h (k : J → ZMod N) : i = k + labels e q x ↔ k = i - labels e q x := by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [shift, of_apply, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, fourierRows, row_sub, add_dotProduct, map_add_eq_mul,
    dotProduct_comm x j, mul_assoc]

theorem rows_shift (x : I → ZMod N) :
    fourierRows (rowLabels e q N) * shift (if (p+q)%2 = 1 then x else -x) =
      clock (labels e p x) * fourierRows (rowLabels e q N) := by
  ext i j
  rw [clock, Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [shift, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, fourierRows, dotProduct_add, map_add_eq_mul, row_dot]
  ring

theorem operator_clock (x : I → ZMod N) :
    operatorMap e p q N (clock x) = shift (labels e q x) := by
  rw [operatorMap, BasisMap.exchange_apply, clock_transpose, ite_self]
  change fourierRows (rowLabels e q N) * clock x * (fourierRows (rowLabels e q N))ᴴ = _
  rw [rows_clock, Matrix.mul_assoc, rows_right, Matrix.mul_one]

theorem operator_shift (x : I → ZMod N) :
    operatorMap e p q N (shift x) = clock (labels e p x) := by
  rw [operatorMap, BasisMap.exchange_apply, shift_transpose, ← apply_ite shift]
  change fourierRows (rowLabels e q N) * shift _ * (fourierRows (rowLabels e q N))ᴴ = _
  rw [rows_shift, Matrix.mul_assoc, rows_right, Matrix.mul_one]

end
end PolymerGas.Duality
