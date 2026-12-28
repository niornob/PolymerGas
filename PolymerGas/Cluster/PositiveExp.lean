import PolymerGas.Cluster.FormalExp
import PolymerGas.Cluster.Convolution

/-! A coefficientwise nonnegative exponential can be bounded at each finite cutoff.
No convergence assumption on the input series is needed. -/

namespace PolymerGas.Cluster
open PowerSeries
noncomputable section

variable (L : PowerSeries ℝ)

theorem power_nonneg (hl : ∀ i, 0 ≤ coeff i L) (j n : ℕ) :
    0 ≤ coeff n (L ^ j) := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split <;> simp
  | succ j ih =>
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (ih _) (hl _)

theorem partial_pow_le (hl : ∀ i, 0 ≤ coeff i L) (j N : ℕ) :
    (∑ n ∈ Finset.range (N+1), coeff n (L ^ j)) ≤
      (∑ n ∈ Finset.range (N+1), coeff n L) ^ j := by
  induction j with
  | zero => simp [coeff_one]
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact (partial_mul_le _ _ (power_nonneg L hl j) hl N).trans
      (mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun _ _ => hl _))

theorem partial_exp_le (hl : ∀ i, 0 ≤ coeff i L) (m N : ℕ) :
    (∑ n ∈ Finset.range (N+1), coeff n (expPart L m)) ≤
      Real.exp (∑ n ∈ Finset.range (N+1), coeff n L) := by
  let t := ∑ n ∈ Finset.range (N+1), coeff n L
  have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => hl _
  have hs := NormedSpace.expSeries_div_hasSum_exp t
  rw [← Real.exp_eq_exp_ℝ] at hs
  simp only [expPart, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine le_trans ?_ ((hs.summable.sum_le_tsum (Finset.range (m+1))
    (fun _ _ => by positivity)).trans_eq hs.tsum_eq)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (partial_pow_le L hl j N) (by positivity)

end
end PolymerGas.Cluster
