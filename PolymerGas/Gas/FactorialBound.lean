import Mathlib.Analysis.Complex.Exponential

/-! The ratio between successive terms is bounded by the exponential at one. -/

namespace PolymerGas.Gas

theorem parent_bound (m : ℕ) :
    ((m : ℝ) + 1) ^ m ≤ (m.factorial : ℝ) * Real.exp 1 ^ m := by
  induction m with
  | zero => norm_num
  | succ n ih =>
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hexp : 1 + (1 / ((n : ℝ) + 1)) ≤ Real.exp (1 / ((n : ℝ) + 1)) :=
        by simpa [add_comm] using Real.add_one_le_exp (1 / ((n : ℝ) + 1))
      have hpow :
          (1 + (1 / ((n : ℝ) + 1))) ^ (n + 1) ≤
            Real.exp (1 / ((n : ℝ) + 1)) ^ (n + 1) := by
        exact pow_le_pow_left₀ (by positivity) hexp _
      have hratio :
          (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 1) ≤ Real.exp 1 := by
        calc
          (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 1) =
              (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) := by
                congr 1
                field_simp
                ring
          _ ≤ Real.exp (1 / ((n : ℝ) + 1)) ^ (n + 1) := hpow
          _ = Real.exp 1 := by
                rw [← Real.exp_nat_mul]
                congr 1
                push_cast
                field_simp
      rw [div_pow, div_le_iff₀ (by positivity), mul_comm (Real.exp 1)] at hratio
      have hih := mul_le_mul_of_nonneg_right ih
        (by positivity : 0 ≤ ((n : ℝ) + 1) * Real.exp 1)
      calc
        ((n.succ : ℝ) + 1) ^ n.succ = ((n : ℝ) + 2) ^ (n + 1) := by
          congr 1
          norm_num [Nat.cast_succ]
          ring
        _ ≤ ((n : ℝ) + 1) ^ (n + 1) * Real.exp 1 := hratio
        _ = ((n : ℝ) + 1) ^ n * (((n : ℝ) + 1) * Real.exp 1) := by
          rw [pow_succ]
          ring
        _ ≤ (n.factorial : ℝ) * Real.exp 1 ^ n *
              (((n : ℝ) + 1) * Real.exp 1) := hih
        _ = ((n + 1).factorial : ℝ) * Real.exp 1 ^ (n + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
          ring

end PolymerGas.Gas
