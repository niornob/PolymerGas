import PolymerGas.Activity.Region
import Mathlib.Analysis.SpecificLimits.Basic

/-! The numerical sum in eq:rooted-KP. Index n denotes a polymer of size n+1.
The root-location estimate is a separate geometric requirement. -/

namespace PolymerGas.Activity
noncomputable section

def hitFactor (D : ℕ) : ℝ := 8 * 2^D * 12^(D+1)

def growth (D : ℕ) : ℝ := 3 * Real.exp 1 * 6^D

theorem scalar_kp (D : ℕ) (z : ℝ) (hz : 0 < z) (hs : z ≤ threshold D) (S : Finset ℕ) :
    (∑ n ∈ S, hitFactor D * (1 + ((n : ℝ)+1))^(D+1) *
      growth D ^ n * (z * Real.exp 1 ^ 2) ^ (n+1)) ≤ 1 := by
  let a := 2^(D+1) * (z * Real.exp 1 ^ 2)
  have hc : 0 < hitFactor D := by unfold hitFactor; positivity
  have hg : 0 < growth D := by unfold growth; positivity
  have ha : 0 < a := by unfold a; positivity
  have hh : hitFactor D * a + growth D * a ≤ 1 := by
    change z ≤ 1 / (2^(D+1) * Real.exp 1 ^ 2 * (hitFactor D + growth D)) at hs
    rw [le_div_iff₀ (by positivity)] at hs
    unfold a
    convert hs using 1
    ring
  have hq : growth D * a < 1 := by linarith [mul_pos hc ha]
  have hq0 : 0 ≤ growth D * a := by positivity
  calc
    _ ≤ ∑ n ∈ S, hitFactor D * a * (growth D * a) ^ n := by
      apply Finset.sum_le_sum
      intro n _
      have h : 1 + ((n : ℝ)+1) ≤ 2 ^ (n+1) := by
        rw [add_comm]
        exact_mod_cast (show n+1+1 ≤ 2^(n+1) from Nat.lt_two_pow_self)
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h (D+1)) hc.le)
        (pow_nonneg hg.le _)) (by positivity)) (le_of_eq ?_)
      rw [← pow_mul, Nat.mul_comm (n+1), pow_mul]
      unfold a
      rw [mul_pow, mul_pow, pow_succ, pow_succ]
      ring
    _ ≤ hitFactor D * a * (1 - growth D * a)⁻¹ := by
      rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one hq0 hq]
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hq0 hq).sum_le_tsum S (fun _ _ => by positivity))
        (by positivity)
    _ ≤ _ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith

end
end PolymerGas.Activity
