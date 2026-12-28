import PolymerGas.Pressure.TraceOrder

/-! A trace of a power of two positive factors is nonnegative and increases
when either factor increases in the positive semidefinite order. -/

namespace PolymerGas.Pressure
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B D : Matrix ι ι ℂ}

theorem swap_steps (A B : Matrix ι ι ℂ) (n : ℕ) :
    ((A*B)^n).trace = ((B*A)^n).trace := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ,← mul_assoc,mul_pow_mul,trace_mul_cycle,← pow_succ']

theorem symmetric_steps (A U : Matrix ι ι ℂ) (n : ℕ) :
    ((A*(Uᴴ*U))^n).trace = ((U*A*Uᴴ)^n).trace := by
  rw [← mul_assoc,swap_steps (A*Uᴴ),← mul_assoc]

theorem steps_nonneg (ha : A.PosSemidef) (hb : B.PosSemidef) (n : ℕ) :
    0 ≤ ((A*B)^n).trace := by
  obtain ⟨U,rfl⟩ := factor_psd hb
  rw [symmetric_steps]
  exact ((ha.mul_mul_conjTranspose_same U).pow n).trace_nonneg

theorem steps_le (ha : A.PosSemidef) (hb : B.PosSemidef) (had : A ≤ D) (n : ℕ) :
    ((A*B)^n).trace.re ≤ ((D*B)^n).trace.re := by
  obtain ⟨U,rfl⟩ := factor_psd hb
  rw [symmetric_steps,symmetric_steps]
  apply trace_power_le (ha.mul_mul_conjTranspose_same U)
  rw [← sub_mul,← mul_sub]
  exact (Matrix.le_iff.mp had).mul_mul_conjTranspose_same U

theorem steps_cost {c : ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (had : A ≤ Real.exp c • D) (n : ℕ) :
    ((A*B)^n).trace.re ≤ Real.exp (n*c) * ((D*B)^n).trace.re := by
  have hh := steps_le ha hb had n
  rwa [smul_mul_assoc,smul_pow,trace_smul,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← Real.exp_nat_mul] at hh

end
end PolymerGas.Pressure
