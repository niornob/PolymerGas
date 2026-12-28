import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace PolymerGas.Cluster
open PowerSeries

theorem partial_mul_le (F G : PowerSeries ℝ) (hf : ∀ i, 0 ≤ coeff i F)
    (hg : ∀ i, 0 ≤ coeff i G) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), coeff n (F*G)) ≤
      (∑ n ∈ Finset.range (N+1), coeff n F) * (∑ n ∈ Finset.range (N+1), coeff n G) := by
  let s := Finset.range (N+1)
  let w := fun p : ℕ × ℕ => coeff p.1 F * coeff p.2 G
  let k := fun p : ℕ × ℕ => p.1 + p.2
  calc
    _ = ∑ n ∈ s, ∑ p ∈ s ×ˢ s with k p = n, w p := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [coeff_mul]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [s, k, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      have h := Finset.mem_range.mp hn
      omega
    _ ≤ ∑ p ∈ s ×ˢ s, w p := by
      rw [Finset.sum_fiberwise_eq_sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ => mul_nonneg (hf _) (hg _)
    _ = _ := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rfl

end PolymerGas.Cluster
