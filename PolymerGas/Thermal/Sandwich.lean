import PolymerGas.Pressure.StepsOrder

namespace PolymerGas.Thermal
open Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sandwich_pow (U X : Matrix ι ι ℂ) (n : ℕ) :
    U * (U * X * U)^n = (U^2 * X)^n * U := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      U * ((U * X * U)^n * (U * X * U)) =
          (U * (U * X * U)^n) * (U * X * U) := by simp [mul_assoc]
      _ = ((U^2 * X)^n * U) * (U * X * U) := by rw [ih]
      _ = ((U^2 * X)^n * (U^2 * X)) * U := by simp [pow_two, mul_assoc]
      _ = (U^2 * X)^(n + 1) * U := by
        rw [← pow_succ]

theorem cut_trace (U X F : Matrix ι ι ℂ) (n : ℕ) :
    Matrix.trace (F * (U * X * U)^(n+1)) =
      Matrix.trace (U * F * U * X * (U^2 * X)^n) := by
  have hpow : (U * X * U)^(n+1) = U * X * (U^2 * X)^n * U := by
    rw [pow_succ']
    calc
      (U * X * U) * (U * X * U)^n =
          U * X * (U * (U * X * U)^n) := by simp [mul_assoc]
      _ = U * X * ((U^2 * X)^n * U) := by
        simpa [mul_assoc] using congrArg (fun z => U * X * z) (sandwich_pow U X n)
      _ = U * X * (U^2 * X)^n * U := by simp only [mul_assoc]
  rw [hpow]
  rw [← mul_assoc F _ U, trace_mul_comm _ U]
  simp only [mul_assoc]

end
end PolymerGas.Thermal
