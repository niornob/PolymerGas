import PolymerGas.Thermal.RowMoment

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Unitary
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B Q W : Matrix I I ℂ}

omit [DecidableEq I] in
theorem row_congr {V R : Matrix I I ℂ} {i : I} (he : ∀ j, V i j = R i j) :
    rowMean V A i = rowMean R A i := by
  simp only [rowMean,mul_apply,conjTranspose_apply,he]

omit [DecidableEq I] in
theorem row_scale (V : Matrix I I ℂ) (c : ℝ) (i : I) :
    rowMean V (c • A) i = c * rowMean V A i := by
  rw [rowMean,mul_smul_comm,smul_mul_assoc,smul_apply,Complex.real_smul,
    Complex.re_ofReal_mul,rowMean]

variable (U : unitary (Matrix I I ℂ))

theorem unit_row (i : I) : rowMean U.valᴴ 1 i = 1 := by
  rw [rowMean,mul_one,conjTranspose_conjTranspose,
    show U.valᴴ * U.val = 1 from coe_star_mul_self U,one_apply_eq,Complex.one_re]

theorem row_trace (T : Matrix I I ℂ) :
    ∑ i, rowMean U.valᴴ T i = (trace T).re := by
  simp only [rowMean,conjTranspose_conjTranspose]
  change (∑ i, ((U.valᴴ * T * U.val) i i).re) = _
  rw [← Complex.re_sum]
  change (trace (U.valᴴ * T * U.val)).re = _
  rw [trace_mul_comm,← Matrix.mul_assoc,show U.val * U.valᴴ = 1 from coe_mul_star_self U,
    one_mul]

theorem selected_row (h : A.PosSemidef) (he : A*Q = A)
    {i : I} (hi : h.1.eigenvalues i ≠ 0) (j : I) :
    (h.1.eigenvectorUnitary.valᴴ * Q) i j = h.1.eigenvectorUnitary.valᴴ i j := by
  let V := h.1.eigenvectorUnitary.val
  let d := fun b => (h.1.eigenvalues b : ℂ)
  have hv : Vᴴ * V = 1 := coe_star_mul_self h.1.eigenvectorUnitary
  have hd : Vᴴ * A = diagonal d * Vᴴ := by
    have hA : A = V * diagonal d * Vᴴ := h.1.spectral_theorem
    rw [hA,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,one_mul]
  have hh : diagonal d * (Vᴴ * Q) = diagonal d * Vᴴ := by
    rw [← Matrix.mul_assoc,← hd,Matrix.mul_assoc,he]
  have ht := congrArg (fun M : Matrix I I ℂ => M i j) hh
  simp only [diagonal_mul] at ht
  exact mul_left_cancel₀ (show d i ≠ 0 by simpa [d] using hi) ht

end
end PolymerGas.Thermal
