import Mathlib.Analysis.Complex.Basic

namespace PolymerGas.Pressure

theorem masked_sum {I : Type} [Fintype I] (s : Finset I) [DecidableEq I]
    (f : I → ℂ) {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) :
    (∑ i, ‖f i - (if i ∈ s then 0 else f i)‖) ≤ s.card * C := by
  classical
  have hsum : (∑ i, ‖f i - (if i ∈ s then 0 else f i)‖) = ∑ i ∈ s, ‖f i‖ := by
    calc
      (∑ i, ‖f i - (if i ∈ s then 0 else f i)‖) =
          ∑ i ∈ Finset.univ, if i ∈ s then ‖f i‖ else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases his : i ∈ s <;> simp [his]
      _ = ∑ i ∈ s, ‖f i‖ := by
        symm
        calc
          (∑ i ∈ s, ‖f i‖) = ∑ i ∈ s, if i ∈ s then ‖f i‖ else 0 := by simp
          _ = ∑ i, if i ∈ s then ‖f i‖ else 0 := by
            apply Finset.sum_subset (Finset.subset_univ s)
            intro i hi his
            simp [his]
  rw [hsum]
  calc
    (∑ i ∈ s, ‖f i‖) ≤ ∑ _i ∈ s, C := Finset.sum_le_sum fun i hi => h i
    _ = s.card * C := by simp [mul_comm]

end PolymerGas.Pressure
