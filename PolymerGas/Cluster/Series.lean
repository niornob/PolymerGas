import PolymerGas.Cluster.Counts
import PolymerGas.Cluster.FormalExp

/-! Scale every activity by X. Connected coefficients give the formal logarithm. -/

namespace PolymerGas.Cluster
open PowerSeries
noncomputable section

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ)

def partitionSeries := PowerSeries.mk (partitionCoeff ζ z)

def logSeries := PowerSeries.mk (logCoeff ζ z)

theorem series_derivative :
    derivative ℂ (partitionSeries ζ z) = derivative ℂ (logSeries ζ z) * partitionSeries ζ z := by
  ext n
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (derivative ℂ (logSeries ζ z)) * coeff j (partitionSeries ζ z))]
  simp only [coeff_derivative, partitionSeries, logSeries, coeff_mk]
  exact coeff_recurrence ζ z n

theorem exponential_formula (n m : ℕ) (h : n ≤ m) :
    partitionCoeff ζ z n =
      ∑ j ∈ Finset.range (m+1), (j.factorial : ℂ)⁻¹ * coeff n (logSeries ζ z ^ j) := by
  have hz : constantCoeff (partitionSeries ζ z) = 1 := by
    simp [partitionSeries, constantCoeff_mk, partitionCoeff, allSum_zero]
  have hl : constantCoeff (logSeries ζ z) = 0 := by
    simp [logSeries, constantCoeff_mk, logCoeff, connectedSum_zero]
  have hh := formal_exp_coeff _ _ hz hl (series_derivative ζ z) n m h
  rw [partitionSeries, coeff_mk, expPart, map_sum] at hh
  simpa only [map_smul, smul_eq_mul] using hh

end
end PolymerGas.Cluster
