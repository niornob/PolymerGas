import PolymerGas.Thermal.RowSelector

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Unitary
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B Q W : Matrix I I ℂ}

theorem weighted_entry (h : A.PosSemidef) (R : Matrix I I ℂ) (i : I) :
    ‖(R * h.1.eigenvectorUnitary.val) i i‖ ^ 2 * h.1.eigenvalues i ≤ rowMean R A i := by
  have he := row_spectral h R i 1
  simp only [pow_one] at he
  rw [he]
  exact Finset.single_le_sum (f := fun j =>
    ‖(R * h.1.eigenvectorUnitary.val) i j‖ ^ 2 * h.1.eigenvalues j)
    (fun j _ => mul_nonneg (sq_nonneg _) (h.eigenvalues_nonneg j)) (Finset.mem_univ i)

theorem unit_diagonal_floor {a : ℝ} (hw : a • (1 : Matrix I I ℂ) ≤ W)
    (U : unitary (Matrix I I ℂ)) (i : I) : a ≤ ‖(U.valᴴ * W * U.val) i i‖ := by
  have h := row_mono hw U.valᴴ i
  rw [row_scale,unit_row,mul_one,rowMean,conjTranspose_conjTranspose] at h
  exact h.trans (Complex.re_le_norm _)

theorem row_floor (h : A.PosSemidef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : a • (1 : Matrix I I ℂ) ≤ W) (hle : b • (W*A*Wᴴ) ≤ B) (i : I) :
    (b*a^2) * h.1.eigenvalues i ≤ rowMean h.1.eigenvectorUnitary.valᴴ B i := by
  let U := h.1.eigenvectorUnitary
  refine le_trans ?_ (row_mono hle U.valᴴ i)
  rw [row_scale,row_product,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (weighted_entry h (U.valᴴ * W) i)) hb
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha
    (unit_diagonal_floor hw U i) 2) (h.eigenvalues_nonneg i)

end
end PolymerGas.Thermal
