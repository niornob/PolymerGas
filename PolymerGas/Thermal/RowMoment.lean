import PolymerGas.Thermal.PowerSpectrum
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Unitary
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B Q W : Matrix I I ℂ}

def rowMean (V A : Matrix I I ℂ) (i : I) := ((V*A*Vᴴ) i i).re

omit [DecidableEq I] in
theorem row_nonneg (h : A.PosSemidef) (V : Matrix I I ℂ) (i : I) :
    0 ≤ rowMean V A i :=
  (Complex.nonneg_iff.mp (h.mul_mul_conjTranspose_same V).diag_nonneg).1

omit [DecidableEq I] in
theorem row_mono (h : A ≤ B) (V : Matrix I I ℂ) (i : I) :
    rowMean V A i ≤ rowMean V B i := by
  have he := row_nonneg (Matrix.le_iff.mp h) V i
  rw [rowMean,mul_sub,sub_mul,sub_apply,Complex.sub_re] at he
  exact sub_nonneg.mp he

theorem row_diagonal (V : Matrix I I ℂ) (x : I → ℝ) (i : I) :
    rowMean V (diagonal (fun j => (x j : ℂ))) i =
      ∑ j, ‖V i j‖ ^ 2 * x j := by
  rw [rowMean,mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,conjTranspose_apply,mul_right_comm,Complex.star_def,
    Complex.mul_conj,Complex.mul_re]
  rw [Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.normSq_eq_norm_sq]

omit [DecidableEq I] in
theorem row_product (V R A : Matrix I I ℂ) (i : I) :
    rowMean V (R*A*Rᴴ) i = rowMean (V*R) A i := by
  simp only [rowMean,conjTranspose_mul,Matrix.mul_assoc]

theorem row_spectral (h : A.PosSemidef) (V : Matrix I I ℂ) (i : I) (n : ℕ) :
    rowMean V (A^n) i =
      ∑ j, ‖(V * h.1.eigenvectorUnitary.val) i j‖ ^ 2 * h.1.eigenvalues j ^ n := by
  rw [spectral_power h,conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,row_product,row_diagonal]

theorem row_jensen (h : A.PosSemidef) (V : Matrix I I ℂ) (i : I)
    (hv : rowMean V 1 i = 1) (n : ℕ) :
    rowMean V A i ^ n ≤ rowMean V (A^n) i := by
  let w := fun j => ‖(V * h.1.eigenvectorUnitary.val) i j‖ ^ 2
  have hw : ∑ j, w j = 1 := by
    simpa [w,hv] using (row_spectral h V i 0).symm
  have he := (convexOn_pow (𝕜 := ℝ) n).map_sum_le
    (fun j _ => sq_nonneg _) hw
    (fun j _ => Set.mem_Ici.mpr (h.eigenvalues_nonneg j))
  have ht := row_spectral h V i 1
  simp only [pow_one] at ht
  rw [ht,row_spectral h]
  exact he

end
end PolymerGas.Thermal
