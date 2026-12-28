import PolymerGas.Cluster.Correction

/-! The majorant for the correction series can itself be substituted for
the remainder. This controls expansion of all its powers. -/

namespace PolymerGas.Cluster
noncomputable section

def logMass (M : ℝ) (j : ℕ) := M ^ (j+1) / ((j+1 : ℕ) : ℝ)

theorem absolute_log {R : ℂ} {M : ℝ} (hm : ‖R‖ ≤ M) (hs : M ≤ 1 / 2) :
    (∀ n, ‖logTerm R n‖ ≤ logMass M n) ∧ Summable (logMass M) ∧
    ∑' n, logMass M n ≤ 2 * M := by
  have hn := (norm_nonneg _).trans hm
  have ht := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1 : ℝ)/2 < 1)).mul_right M
  have hb (j : ℕ) : logMass M j ≤ (1/2 : ℝ)^j * M := by
    rw [logMass,pow_succ]
    refine (div_le_self (by positivity) ?_).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hs j) hn)
    push_cast
    simp
  have hsum : Summable (logMass M) :=
    ht.summable.of_nonneg_of_le (fun n => by unfold logMass; positivity) hb
  refine ⟨?_,hsum, (hsum.tsum_le_tsum hb ht.summable).trans_eq ?_⟩
  · intro j
    simp only [logTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, logMass]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm _) (by positivity)
  · rw [ht.tsum_eq]
    norm_num

end
end PolymerGas.Cluster
