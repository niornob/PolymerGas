import Mathlib.Analysis.SpecificLimits.Basic

namespace PolymerGas.Activity

theorem geometric_cut {q : ℝ} (h : 0 ≤ q) (hq : q < 1) (r : ℕ)
    (s : Finset ℕ) (hs : ∀ i ∈ s, r ≤ i) :
    ∑ i ∈ s, q ^ i ≤ q ^ r / (1 - q) := by
  have hsum : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one h hq
  have hnonneg : ∀ n : ℕ, 0 ≤ q ^ n := fun n => pow_nonneg h n
  let t := s.image (fun i => i - r)
  have hshift : (∑ i ∈ s, q ^ (i - r)) = ∑ n ∈ t, q ^ n := by
    dsimp [t]
    apply Finset.sum_bij (s := s) (t := t) (fun i _ => i - r)
    · intro i hi
      exact Finset.mem_image_of_mem _ hi
    · intro i hi j hj hij
      have hi' := hs i hi
      have hj' := hs j hj
      omega
    · intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      exact ⟨i, hi, rfl⟩
    · intro i hi
      rfl
  calc
    ∑ i ∈ s, q ^ i = ∑ i ∈ s, q ^ r * q ^ (i - r) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← pow_add, Nat.add_sub_of_le (hs i hi)]
    _ = q ^ r * ∑ i ∈ s, q ^ (i - r) := by rw [Finset.mul_sum]
    _ = q ^ r * ∑ n ∈ t, q ^ n := by rw [hshift]
    _ ≤ q ^ r * ∑' n : ℕ, q ^ n := by
      apply mul_le_mul_of_nonneg_left
      · exact hsum.sum_le_tsum t (fun n _ => hnonneg n)
      · exact hnonneg r
    _ = q ^ r / (1 - q) := by rw [tsum_geometric_of_lt_one h hq]; ring

end PolymerGas.Activity
