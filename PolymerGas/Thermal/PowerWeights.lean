import PolymerGas.Thermal.Density
import Mathlib.Data.Finset.Max

namespace PolymerGas.Thermal

open scoped BigOperators

noncomputable section

theorem power_weights {I : Type} [Fintype I] [Nonempty I] (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) {n m : ℕ}
    (hn : 0 < ∑ i, x i ^ n) (hm : 0 < ∑ i, x i ^ m) (hle : n ≤ m) (j : I) :
    ((∑ i, x i ^ (n+n)) / (∑ i, x i ^ n)^2) *
      (x j ^ m / (∑ i, x i ^ m)) ≤ x j ^ n / (∑ i, x i ^ n) := by
  classical
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image Finset.univ x (by simp)
  have hkj : x j ≤ x k := hmax j (by simp)
  let A : ℝ := ∑ i, x i ^ n
  let B : ℝ := ∑ i, x i ^ m
  let C : ℝ := ∑ i, x i ^ (n+n)
  have hA : 0 < A := hn
  have hB : 0 < B := hm
  have hxk : 0 ≤ x k := hx k
  have hC : C ≤ A * x k ^ n := by
    dsimp [C, A]
    calc
      ∑ i, x i ^ (n+n) = ∑ i, x i ^ n * x i ^ n := by
        congr 1
        funext i
        rw [pow_add]
      _ ≤ ∑ i, x i ^ n * x k ^ n := by
        apply Finset.sum_le_sum
        intro i hi
        have himax : x i ≤ x k := hmax i (by simp)
        have hle' : x i ^ n ≤ x k ^ n := pow_le_pow_left₀ (hx i) himax n
        exact mul_le_mul_of_nonneg_left hle' (pow_nonneg (hx i) n)
      _ = (∑ i, x i ^ n) * x k ^ n := by rw [Finset.sum_mul]
  have hBmax : x k ^ m ≤ B := by
    dsimp [B]
    calc
      x k ^ m ≤ ∑ i ∈ Finset.univ, x i ^ m :=
        Finset.single_le_sum (fun i hi => pow_nonneg (hx i) m) (by simp)
      _ = ∑ i, x i ^ m := by simp
  have hpow : x k ^ n * x j ^ m ≤ x k ^ m * x j ^ n := by
    rcases Nat.exists_eq_add_of_le hle with ⟨d, rfl⟩
    rw [pow_add, pow_add]
    have hmul := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hx j) hkj d)
      (mul_nonneg (pow_nonneg hxk n) (pow_nonneg (hx j) n))
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hcross : C * x j ^ m ≤ A * B * x j ^ n := by
    calc
      C * x j ^ m ≤ A * x k ^ n * x j ^ m :=
        mul_le_mul_of_nonneg_right hC (pow_nonneg (hx j) m)
      _ ≤ A * (x k ^ m * x j ^ n) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow hA.le
      _ ≤ A * (B * x j ^ n) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hBmax (pow_nonneg (hx j) n)) hA.le
      _ = A * B * x j ^ n := by ring
  change (C / A ^ 2) * (x j ^ m / B) ≤ x j ^ n / A
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) hA).2
  have hmul := mul_le_mul_of_nonneg_right hcross hA.le
  nlinarith [hmul]

end
end PolymerGas.Thermal
