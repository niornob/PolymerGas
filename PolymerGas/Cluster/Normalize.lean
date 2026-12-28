import PolymerGas.Cluster.Counts

namespace PolymerGas.Cluster

theorem normalize_count (n j : ℕ) (hj : j ≤ n) (B T : ℝ) :
    (n.choose j : ℝ) * ((j + 1 : ℝ) * ((j.factorial : ℝ) * B * ((n-j).factorial * T))) =
      ((n+1).factorial : ℝ) * (((j + 1 : ℝ) * B * T) / (n + 1 : ℝ)) := by
  have he : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n-j).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  calc
    (n.choose j : ℝ) * ((j + 1 : ℝ) * ((j.factorial : ℝ) * B * ((n-j).factorial * T))) =
        (n.choose j : ℝ) * (j.factorial : ℝ) * ((n-j).factorial : ℝ) * ((j+1 : ℝ) * B * T) := by ring
    _ = (n.factorial : ℝ) * ((j+1 : ℝ) * B * T) := by rw [he]
    _ = ((n+1).factorial : ℝ) * (((j + 1 : ℝ) * B * T) / (n + 1 : ℝ)) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp

example (n : ℕ) (B T : ℝ) :
    (n.choose 0 : ℝ) * ((1 : ℝ) * (((0 : ℕ).factorial : ℝ) * B * ((n-0).factorial * T))) =
      ((n+1).factorial : ℝ) * (((1 : ℝ) * B * T) / (n + 1 : ℝ)) := by
  simpa using normalize_count n 0 (Nat.zero_le n) B T

example (n : ℕ) (B T : ℝ) :
    (n.choose n : ℝ) * ((n + 1 : ℝ) * ((n.factorial : ℝ) * B * ((n-n).factorial * T))) =
      ((n+1).factorial : ℝ) * (((n + 1 : ℝ) * B * T) / (n + 1 : ℝ)) := by
  simpa using normalize_count n n (Nat.le_refl n) B T

end PolymerGas.Cluster
