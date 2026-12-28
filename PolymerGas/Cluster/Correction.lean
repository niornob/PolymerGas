import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The principal logarithm near one supplies the correction to the small gas. -/

namespace PolymerGas.Cluster
noncomputable section

def logTerm (R : ℂ) (j : ℕ) := (-1 : ℂ) ^ (j+2) * R ^ (j+1) / ((j+1 : ℕ) : ℂ)

theorem large_log {R : ℂ} (hr : ‖R‖ ≤ 1 / 2) :
    HasSum (logTerm R) (Complex.log (1 + R)) ∧ Summable (fun n => ‖logTerm R n‖) ∧
    ‖Complex.log (1 + R)‖ ≤ 2 * ‖R‖ ∧ Complex.exp (Complex.log (1 + R)) = 1 + R := by
  have hlt : ‖R‖ < 1 := hr.trans_lt (by norm_num)
  have h := Complex.hasSum_taylorSeries_log hlt
  have hsum : HasSum (logTerm R) (Complex.log (1 + R)) := by
    have hh := (hasSum_nat_add_iff' 1).mpr h
    change HasSum (fun n => logTerm R n) _
    simpa [logTerm, Nat.add_assoc] using hh
  have hn : 1 + R ≠ 0 := by
    intro he
    have he' : R = -1 := by linear_combination he
    simp [he'] at hlt
  exact ⟨hsum,hsum.summable.norm,(Complex.norm_log_one_add_half_le_self hr).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)),Complex.exp_log hn⟩

end
end PolymerGas.Cluster
