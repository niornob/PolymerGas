import PolymerGas.Gas.Rooted
import PolymerGas.Gas.FactorialBound

/-! The rooted support bound follows by counting parent choices with
multiplicity. It does not require an exact formula for the number of trees. -/

namespace PolymerGas.Gas.Contact
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] (G : Contact I) (u : I) {Δ : ℕ}

theorem rooted_support_count (hd : G.DegreeLE Δ) (n : ℕ) (hn : 1 ≤ n) :
    (Fintype.card (G.RootSets u n) : ℝ) ≤ (Real.exp 1 * Δ) ^ (n-1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Nat.succ_sub_one]
  have h : (Fintype.card (G.RootSets u (m+1)) : ℝ) * (m.factorial : ℝ) ≤
      (((m : ℝ)+1) * Δ) ^ m := by
    exact_mod_cast labelled_bound G u hd m
  rw [mul_pow] at h
  have hp : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  apply le_of_mul_le_mul_right _ hp
  refine h.trans ((mul_le_mul_of_nonneg_right (parent_bound m)
    (pow_nonneg (Nat.cast_nonneg Δ) m)).trans_eq ?_)
  rw [mul_pow]
  ring

end PolymerGas.Gas.Contact
