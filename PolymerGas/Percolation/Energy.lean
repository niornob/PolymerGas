import PolymerGas.Percolation.LowPart
import Mathlib.Data.Real.Sqrt

/-! Two Cauchy inequalities concentrate the low-degree Fourier mass of
a signed bit difference on the event that a flip changes the output. -/
namespace PolymerGas.Percolation
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem average_mul_sq (f g : (I → Bool) → ℝ) :
    (average (fun x => f x * g x))^2 ≤
      average (fun x => f x ^ 2) * average (fun x => g x ^ 2) := by
  unfold average
  rw [mul_pow, mul_mul_mul_comm _ (∑ i, f i ^ 2), ← sq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg _)

omit [Fintype I] in
theorem bitDiff_cube (j : I) (g : (I → Bool) → ℝ) (hg : ∀ x, g x = -1 ∨ g x = 1)
    (x : I → Bool) : bitDiff j g x ^ 3 = bitDiff j g x := by
  unfold bitDiff
  rcases hg x with h | h <;> rcases hg (bitFlip j x) with h' | h' <;> norm_num [h,h']

theorem sparse_pair (h f : (I → Bool) → ℝ) (hf : ∀ x, f x ^ 3 = f x) :
    (average (fun x => h x * f x))^4 ≤
      average (fun x => h x ^ 4) * (average (fun x => f x ^ 2))^3 := by
  have hf4 (x : I → Bool) : (f x ^ 2)^2 = f x ^ 2 := by
    calc
      _ = f x ^ 3 * f x := by ring
      _ = _ := by rw [hf, sq]
  have h3 (x : I → Bool) : h x * f x * f x ^ 2 = h x * f x := by
    rw [mul_assoc, ← pow_succ', hf]
  have h1 := average_mul_sq (fun x => h x * f x) (fun x => f x ^ 2)
  simp only [h3, hf4, mul_pow] at h1
  have h2 := average_sq_mul_sq_cauchy h f
  have h4 (x : I → Bool) : f x ^ 4 = f x ^ 2 := by
    simpa only [← pow_mul] using hf4 x
  simp only [h4] at h2
  have hh := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow, ← pow_mul] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans
  exact le_of_eq (by ring)

theorem lowPart_bound (k : ℕ) (f : (I → Bool) → ℝ) (hf : ∀ x, f x ^ 3 = f x) :
    average (fun x => lowPart k f x ^ 2) ≤
      3^k * average (fun x => f x ^ 2) * Real.sqrt (average (fun x => f x ^ 2)) := by
  let A := average (fun x => lowPart k f x ^ 2)
  let B := average (fun x => f x ^ 2)
  have ha : 0 ≤ A := average_square_nonneg _
  have hb : 0 ≤ B := average_square_nonneg _
  change A ≤ 3^k * B * Real.sqrt B
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    positivity
  have hp := sparse_pair (lowPart k f) f hf
  rw [lowPart_pair] at hp
  have hq : A^4 ≤ 9^k * A^2 * B^3 :=
    hp.trans (mul_le_mul_of_nonneg_right (lowPart_fourth k f) (pow_nonneg hb 3))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hb, mul_pow, pow_right_comm (3:ℝ) k 2]
  apply le_of_mul_le_mul_left _ (show 0 < A^2 by positivity)
  calc
    _ = A^4 := by ring
    _ ≤ _ := hq
    _ = _ := by norm_num; ring

end
end PolymerGas.Percolation
