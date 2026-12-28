import PolymerGas.Percolation.Cube
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace PolymerGas.Percolation

theorem fourth_mix_identity (a b : ℝ) :
    ((a + b) ^ 4 + (a - b) ^ 4) / 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 + b ^ 4 := by
  ring

theorem average_sq_mul_sq_cauchy {I : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → Bool) → ℝ) :
    (average (fun x => f x ^ 2 * g x ^ 2)) ^ 2 ≤
      average (fun x => f x ^ 4) * average (fun x => g x ^ 4) := by
  classical
  let n : ℝ := (Fintype.card (I → Bool) : ℝ)
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos
  unfold average
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : I → Bool => f x ^ 2) (fun x => g x ^ 2)
  have hscaled := mul_le_mul_of_nonneg_left hsum (sq_nonneg (n⁻¹))
  have hf : (∑ x, (f x ^ 2) ^ 2) = ∑ x, f x ^ 4 := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hg : (∑ x, (g x ^ 2) ^ 2) = ∑ x, g x ^ 4 := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hnorm : (n⁻¹) ^ 2 * (∑ x, f x ^ 2 * g x ^ 2) ^ 2 ≤
      (n⁻¹ * ∑ x, f x ^ 4) * (n⁻¹ * ∑ x, g x ^ 4) := by
    calc
      (n⁻¹) ^ 2 * (∑ x, f x ^ 2 * g x ^ 2) ^ 2 ≤
          (n⁻¹) ^ 2 * ((∑ x, f x ^ 4) * ∑ x, g x ^ 4) := by
        simpa only [hf, hg] using hscaled
      _ = (n⁻¹ * ∑ x, f x ^ 4) * (n⁻¹ * ∑ x, g x ^ 4) := by ring
  simpa [n, mul_pow, mul_assoc, mul_left_comm, mul_comm] using hnorm

theorem average_square_nonneg {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) : 0 ≤ average (fun x => f x ^ 2) :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)

/-- The induction step only needs moment estimates on the two polynomials
left after splitting off a bit. -/
theorem fourth_mix_bound {I : Type} [Fintype I] [DecidableEq I]
    (k : ℕ) (f g : (I → Bool) → ℝ)
    (hf : average (fun x => f x ^ 4) ≤ 9^(k+1) * (average (fun x => f x ^ 2))^2)
    (hg : average (fun x => g x ^ 4) ≤ 9^k * (average (fun x => g x ^ 2))^2) :
    average (fun x => ((f x + g x)^4 + (f x - g x)^4) / 2) ≤
      9^(k+1) * (average (fun x => f x ^ 2) + average (fun x => g x ^ 2))^2 := by
  have h4 (h : (I → Bool) → ℝ) : 0 ≤ average (fun x => h x ^ 4) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by positivity)
  have hcross : average (fun x => f x ^ 2 * g x ^ 2) ≤
      3 * 9^k * average (fun x => f x ^ 2) * average (fun x => g x ^ 2) := by
    apply le_of_sq_le_sq _ (mul_nonneg
      (mul_nonneg (by positivity) (average_square_nonneg f)) (average_square_nonneg g))
    apply (average_sq_mul_sq_cauchy f g).trans
    apply (mul_le_mul hf hg (h4 g) ((h4 f).trans hf)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)
  have he : average (fun x => ((f x + g x)^4 + (f x - g x)^4) / 2) =
      average (fun x => f x ^ 4) + 6 * average (fun x => f x ^ 2 * g x ^ 2) +
      average (fun x => g x ^ 4) := by
    simp only [fourth_mix_identity, average, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  rw [he]
  apply (add_le_add (add_le_add hf (mul_le_mul_of_nonneg_left hcross (by norm_num : (0:ℝ) ≤ 6))) hg).trans
  rw [pow_succ]
  nlinarith [show 0 ≤ (9:ℝ)^k * (average (fun x => g x ^ 2))^2 by positivity]

end PolymerGas.Percolation
