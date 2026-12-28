import PolymerGas.Thermal.RowFloor

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Unitary
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B Q W : Matrix I I ℂ}

/-- The positive eigenspaces of A lie in the selected range. Zero
eigenvalues need no normalization or choice of compatible basis. -/
theorem selected_trace (h : A.PosSemidef) (hq : A * Q = A) (hB : B.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : a • (1 : Matrix I I ℂ) ≤ W) (hle : b • (W*A*Wᴴ) ≤ B)
    (m : ℕ) [NeZero m] :
    (b*a^2)^m * (trace (A^m)).re ≤ (trace (Q * B^m * Qᴴ)).re := by
  let U := h.1.eigenvectorUnitary
  rw [← row_trace U (Q * B^m * Qᴴ),spectral_trace h,Complex.ofReal_re,
    spectralSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [row_product]
  by_cases hi : h.1.eigenvalues i = 0
  · rw [hi,zero_pow (NeZero.ne m),mul_zero]
    exact row_nonneg (hB.pow m) _ _
  rw [row_congr (selected_row h hq hi),← mul_pow]
  have he := row_floor h ha hb hw hle i
  exact (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hb (sq_nonneg _))
    (h.eigenvalues_nonneg i)) he m).trans (row_jensen hB _ _ (unit_row U i) m)

end
end PolymerGas.Thermal
