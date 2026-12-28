import PolymerGas.Percolation.Energy

/-! The dimension-free two-parameter Boolean influence estimate. A common
upper bound works also for the empty cube and for growing sampling precision. -/
namespace PolymerGas.Percolation
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem walsh_variance_split (g : (I → Bool) → ℝ) (k : ℕ) :
    average (fun x => g x ^ 2) - (average g)^2 =
      (∑ s ∈ Finset.univ.filter (fun s : Finset I => k < s.card), (coeff g s)^2) +
      ∑ s ∈ Finset.univ.filter (fun s : Finset I => s.Nonempty ∧ s.card ≤ k), (coeff g s)^2 := by
  have he : coeff g ∅ = average g := by simp [coeff, walsh]
  have h0 : (average g)^2 =
      ∑ s : Finset I, if s = ∅ then (coeff g s)^2 else 0 := by simp [he]
  rw [sub_eq_iff_eq_add, h0]
  have hp : average (fun x => g x ^ 2) = ∑ s : Finset I, (coeff g s)^2 := by
    simp only [sq, walsh_parseval]
  rw [hp, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hz : s = ∅
  · subst s
    simp
  have hs := Finset.nonempty_iff_ne_empty.mpr hz
  rcases lt_or_ge k s.card with h | h
  · simp [hz,h,not_le.mpr h]
  · simp [hz,hs,h,not_lt.mpr h]

theorem fair_influence_bound (g : (I → Bool) → ℝ) (hg : ∀ x, g x = -1 ∨ g x = 1)
    (k : ℕ) (M : ℝ) (hM : ∀ j, influence g j ≤ M) :
    average (fun x => g x ^ 2) - (average g)^2 ≤
      (∑ j, influence g j) / ((k : ℝ) + 1) +
        3^k * (∑ j, influence g j) * Real.sqrt M := by
  rw [walsh_variance_split g k]
  apply add_le_add (coefficient_tail_bound g k)
  apply (nonempty_low_degree_coeff_le_bitDiffEnergy g k).trans
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← lowPart_energy]
  apply (lowPart_bound k (bitDiff j g) (bitDiff_cube j g hg)).trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hM j))
    (mul_nonneg (by positivity) (average_square_nonneg _))

end
end PolymerGas.Percolation
