import PolymerGas.Thermal.FixedStep

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open NormedSpace Pressure
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {A B C D : Matrix I I ℂ}

omit [DecidableEq I] in
theorem sandwich_mono (h : A ≤ B) (V : Matrix I I ℂ) : V*A*Vᴴ ≤ V*B*Vᴴ := by
  rw [Matrix.le_iff,← sub_mul,← mul_sub]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same V

omit [Fintype I] [DecidableEq I] in
theorem matrix_scale_mono (h : A ≤ B) {c : ℝ} (hc : 0 ≤ c) : c • A ≤ c • B := by
  rw [Matrix.le_iff,← smul_sub]
  exact (Matrix.le_iff.mp h).smul hc

variable [Nonempty I] {t : ℝ}

theorem layer_lower (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : Commute A B) (ht : 0 ≤ t) :
    Real.exp (-(t*‖A-B‖)) • exp ((-t) • B) ≤ exp ((-t) • A) := by
  have hr : IsSelfAdjoint (-t) := by simp [IsSelfAdjoint]
  have h := layer_upper (hr.smul hb) (hr.smul ha)
    ((hab.symm.smul_left (-t)).smul_right (-t)) le_rfl
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ht,norm_sub_rev] at h
  have hh := matrix_scale_mono h (Real.exp_pos (-(t*‖A-B‖))).le
  rwa [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul] at hh

theorem exp_floor (ha : IsSelfAdjoint A) (ht : 0 ≤ t) :
    Real.exp (-(t*‖A‖)) • (1 : Matrix I I ℂ) ≤ exp ((-t) • A) := by
  simpa using layer_lower ha (IsSelfAdjoint.zero _) (Commute.zero_right A) ht

end
end PolymerGas.Thermal
