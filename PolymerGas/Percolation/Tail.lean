import PolymerGas.Percolation.Parseval
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PolymerGas.Percolation
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The Fourier mass above degree `k` is controlled by total influence. -/
theorem coefficient_tail_bound (g : (I → Bool) → ℝ) (k : ℕ) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset I => k < s.card), (coeff g s)^2) ≤
      (∑ j, influence g j) / ((k : ℝ) + 1) := by
  have hterm (s : Finset I) :
      (if k < s.card then (coeff g s)^2 else 0) ≤
        ((s.card : ℝ) * (coeff g s)^2) / ((k : ℝ) + 1) := by
    by_cases hs : k < s.card
    · have hc : (k : ℝ) + 1 ≤ (s.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hs
      have hsq : 0 ≤ (coeff g s)^2 := sq_nonneg _
      rw [if_pos hs]
      exact (le_div_iff₀ (by positivity)).2 (by nlinarith)
    · simp [hs]
      positivity
  calc
    (∑ s ∈ Finset.univ.filter (fun s : Finset I => k < s.card), (coeff g s)^2)
        = ∑ s : Finset I, (if k < s.card then (coeff g s)^2 else 0) := by
          simp [Finset.sum_filter]
    _ ≤ ∑ s : Finset I, ((s.card : ℝ) * (coeff g s)^2) / ((k : ℝ) + 1) :=
          Finset.sum_le_sum fun s _ => hterm s
    _ = (∑ s : Finset I, (s.card : ℝ) * (coeff g s)^2) / ((k : ℝ) + 1) := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
    _ = (∑ j, influence g j) / ((k : ℝ) + 1) := by rw [total_influence]

/-- The degree restricted bit difference energy in direction `j`. -/
def lowDegreeBitDiffEnergy (g : (I → Bool) → ℝ) (k : ℕ) (j : I) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset I => s.Nonempty ∧ s.card ≤ k),
    (coeff (bitDiff j g) s)^2

/-- Every nonconstant low degree coefficient is counted at least once among
the low degree bit difference energies. -/
theorem nonempty_low_degree_coeff_le_bitDiffEnergy
    (g : (I → Bool) → ℝ) (k : ℕ) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset I => s.Nonempty ∧ s.card ≤ k),
      (coeff g s)^2) ≤ ∑ j, lowDegreeBitDiffEnergy g k j := by
  unfold lowDegreeBitDiffEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hcard : 1 ≤ s.card := Finset.one_le_card.mpr hs.1
  have hsum :
      ∑ j, (if j ∈ s then coeff g s else 0)^2 = (s.card : ℝ) * (coeff g s)^2 := by
    have hsquare (p : Prop) [Decidable p] (a : ℝ) : (if p then a else 0)^2 = if p then a^2 else 0 := by
      split_ifs <;> simp
    simp_rw [hsquare]
    rw [← Finset.sum_filter]
    simp
  simp only [coeff_bitDiff]
  rw [hsum]
  have hq : 0 ≤ (coeff g s)^2 := sq_nonneg _
  have hc : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hcard
  nlinarith

end
end PolymerGas.Percolation
