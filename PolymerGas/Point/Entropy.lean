import PolymerGas.Point.RootCount

/-! A positive tilt bounds the binomial cost of finding k edges among the vertex queries. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section



theorem choose_tilt {η : ℝ} (he : 0 < η) (p k : ℕ) :
    (p.choose k : ℝ) ≤ (1+η)^p / η^k := by
  rw [le_div_iff₀ (pow_pos he _)]
  by_cases hk : k ≤ p
  · rw [add_comm (1:ℝ),add_pow,mul_comm (p.choose k : ℝ)]
    have hh := Finset.single_le_sum (f := fun i => η^i * (1:ℝ)^(p-i) * p.choose i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    simpa only [one_pow,mul_one] using hh
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
    positivity

theorem root_location (D k n : ℕ) :
    (1 + (k:ℝ) + n)^D ≤ ((2:ℝ)^D)^(k+n) := by
  have hh : 1 + (k:ℝ) + n ≤ (2:ℝ)^(k+n) := by
    have hg : k+n < 2^(k+n) := Nat.lt_two_pow_self
    have : 1 + k + n ≤ 2^(k+n) := by omega
    exact_mod_cast this
  rw [← pow_mul,mul_comm D, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hh _

theorem root_count_tilt {η T : ℝ} (he : 0 < η) {Δ : ℕ} (ht : (1+η)^Δ = T)
    (N v k n : ℕ) : (rootCount N Δ v k n : ℝ) ≤
    ((T^(v+k+n) * (1+η)) / η^k) * ((2:ℝ)^Δ)^(k+n) * 2 * (N:ℝ)^(1+2*k+n) := by
  simp only [rootCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h := choose_tilt he (Δ*(v+k+n)+1) k
  rw [pow_succ,pow_mul,ht] at h
  rw [pow_succ (2:ℝ),pow_mul (2:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity))
    (by positivity)

end
end PolymerGas.Point
