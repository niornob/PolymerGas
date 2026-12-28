import PolymerGas.Activity.Profile
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Definition 4.2(i), with k ranging over the two defect degrees. -/

namespace PolymerGas.Activity
noncomputable section

def threshold (d : ℕ) : ℝ :=
  1 / (2^(d+1) * Real.exp 1 ^ 2 * (8*2^d*12^(d+1) + 3*Real.exp 1*6^d))

def duration (ε J : ℝ) := 2 * Real.log (1/ε) / J

def budget (N : ℕ) (ε : ℝ) := 1 + ((N : ℝ)-1) * ε^2

structure Extended (N d P : ℕ) (ε J β s : ℝ) : Prop where
  range : 2 ≤ P ∧ P+2 ≤ d
  coupling : 0 < J
  source : 0 ≤ s
  small : 0 < N * ε ∧ N * ε ≤ threshold d
  cold : duration ε J ≤ β
  field : Real.exp (2 * duration ε J * s) - 1 <
    N * ε / budget N ε ^ (2 * max P (d-P))

theorem threshold_lt_one (d : ℕ) : threshold d < 1 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have he' : 1 ≤ Real.exp 1 ^ 2 := one_le_pow₀ he
  have h₂ : (1 : ℝ) ≤ 2 ^ (d+1) := one_le_pow₀ (by norm_num)
  have h₃ : (1 : ℝ) ≤ 6 ^ d := one_le_pow₀ (by norm_num)
  have h₄ : (1 : ℝ) < 8 * 2^d * 12^(d+1) + 3 * Real.exp 1 * 6^d := by
    have h₅ : (0 : ℝ) < 8 * 2^d * 12^(d+1) := by positivity
    nlinarith [one_le_mul_of_one_le_of_one_le he h₃]
  have hb := one_le_mul_of_one_le_of_one_le h₂ he'
  have hg := h₄.trans_le (le_mul_of_one_le_left (zero_lt_one.trans h₄).le hb)
  rw [threshold, div_lt_iff₀ (zero_lt_one.trans hg), one_mul]
  exact hg

namespace Extended
variable {N d P k : ℕ} [NeZero N] {ε J β s : ℝ} (h : Extended N d P ε J β s)

include h

theorem eps : 0 < ε ∧ ε < 1 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  have hp := pos_of_mul_pos_right h.small.1 (Nat.cast_nonneg N)
  exact ⟨hp, (le_mul_of_one_le_left hp.le hn).trans_lt (h.small.2.trans_lt (threshold_lt_one d))⟩

theorem duration_pos : 0 < duration ε J := by
  exact div_pos (mul_pos (by norm_num) (Real.log_pos ((one_lt_div h.eps.1).mpr h.eps.2))) h.coupling

theorem half_cost : Real.exp (-J * duration ε J / 2) = ε := by
  rw [duration, one_div, Real.log_inv, show -J * (2 * -Real.log ε / J) / 2 =
    Real.log ε by have := h.coupling; field_simp, Real.exp_log h.eps.1]

theorem column_budget : allowance N β J ≤ budget N ε := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hn))
  rw [← h.half_cost, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h.cold h.coupling.le]

theorem per_site (hk : k ≤ max P (d-P)) :
    (Real.exp (2 * duration ε J * s) - 1) * allowance N β J ^ (2*k) < N * ε := by
  have ha := allowance_one N β J
  have hp := ha.trans h.column_budget
  have hu : 0 ≤ Real.exp (2*duration ε J*s) - 1 := sub_nonneg.mpr (Real.one_le_exp
    (mul_nonneg (mul_nonneg (by norm_num) h.duration_pos.le) h.source))
  have hl := pow_le_pow_left₀ (zero_le_one.trans ha) h.column_budget (2*k)
  have he := pow_le_pow_right₀ hp (Nat.mul_le_mul_left 2 hk)
  exact (mul_le_mul_of_nonneg_left (hl.trans he) hu).trans_lt
    ((lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hp) _)).mp h.field)

theorem slice_small : Real.exp (2 * duration ε J * s) - 1 < 1 := by
  have h0 := h.per_site (Nat.zero_le _)
  rw [Nat.mul_zero, pow_zero, mul_one] at h0
  exact h0.trans (h.small.2.trans_lt (threshold_lt_one d))

theorem coarse_bound (hk : k ≤ max P (d-P)) (v r : ℕ) :
    (N * Real.exp (-J * duration ε J / 2)) ^ v *
      ((Real.exp (2 * duration ε J * s) - 1) * allowance N β J ^ (2*k)) ^ r ≤
      (N * ε) ^ (v+r) := by
  have ha := zero_le_one.trans (allowance_one N β J)
  have hu : 0 ≤ Real.exp (2*duration ε J*s) - 1 := sub_nonneg.mpr (Real.one_le_exp
    (mul_nonneg (mul_nonneg (by norm_num) h.duration_pos.le) h.source))
  rw [h.half_cost, pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hu (pow_nonneg ha _)) (h.per_site hk).le r)
    (pow_nonneg h.small.1.le _)

end Extended
end
end PolymerGas.Activity
