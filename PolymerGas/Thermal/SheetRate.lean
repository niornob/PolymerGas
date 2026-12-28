import PolymerGas.Thermal.PinnedBasis

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {N D L k q : ℕ} [NeZero N] {β C s : ℝ}

def localCost (N D : ℕ) (β C s : ℝ) := Real.log N + 2 * β * (2 * D * C + s)

def sheetRate (N D k q : ℕ) (β C s : ℝ) :=
  max 1 (localCost N D β C s * (max (pinCost D k) (pinCost D q) : ℕ))

theorem localCost_nonneg (hb : 0 ≤ β) (hC : 0 ≤ C) (hs : 0 ≤ s) :
    0 ≤ localCost N D β C s := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  exact add_nonneg (Real.log_nonneg h) (by positivity)

omit [NeZero N] in
theorem sheetRate_pos : 0 < sheetRate N D k q β C s :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem area_lower (hb : 0 ≤ β) (hC : 0 ≤ C) (hs : 0 ≤ s)
    {n j : ℕ} (hn : n ≤ pinCost D j * L^(j+1)) (hj : j = k ∨ j = q) :
    Real.exp (-sheetRate N D k q β C s * (L:ℝ)^(j+1)) ≤
      Real.exp (-(2*(β*((2 * D * C + s) * n)))) / (N:ℝ)^n := by
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hd : pinCost D j ≤ max (pinCost D k) (pinCost D q) := by
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hn' : (n:ℝ) ≤ (max (pinCost D k) (pinCost D q) : ℕ) * (L:ℝ)^(j+1) := by
    exact_mod_cast hn.trans (Nat.mul_le_mul_right _ hd)
  have hh : localCost N D β C s * n ≤ sheetRate N D k q β C s * (L:ℝ)^(j+1) := by
    refine (mul_le_mul_of_nonneg_left hn' (localCost_nonneg hb hC hs)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [← Real.exp_log (pow_pos hN n),← Real.exp_sub,Real.log_pow,Real.exp_le_exp,neg_mul]
  refine (neg_le_neg hh).trans_eq ?_
  unfold localCost
  ring

end
end PolymerGas.Thermal
