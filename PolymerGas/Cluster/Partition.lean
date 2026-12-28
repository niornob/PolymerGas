import PolymerGas.Cluster.Absolute

/-! Evaluation of the formal exponential once the connected series converges. -/

namespace PolymerGas.Cluster
open PowerSeries
noncomputable section

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ)

def partition := ∑' n, partitionCoeff ζ z n

def clusterLog := ∑' n, logCoeff ζ z n

theorem partition_finite (hd : ∀ a, ζ a a = -1) :
    partition ζ z = ∑ n ∈ Finset.range (Fintype.card P + 1), partitionCoeff ζ z n := by
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [partitionCoeff, allSum_cutoff ζ z hd (by omega : Fintype.card P < n), mul_zero]

theorem exp_clusterLog (h : Summable (logCoeff ζ z)) :
    Complex.exp (clusterLog ζ z) = partition ζ z := by
  let L := logSeries ζ z
  have ha : Absolute L := by
    simpa only [Absolute, L, logSeries, coeff_mk] using h.norm
  have hl : constantCoeff L = 0 := by
    simp [L, logSeries, constantCoeff_mk, logCoeff, connectedSum_zero]
  have hv : clusterLog ζ z = value L := by simp only [clusterLog, value, L, logSeries, coeff_mk]
  rw [hv, Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp (value L)).tsum_eq]
  calc
    _ = ∑' j : ℕ, ∑' n, (j.factorial : ℂ)⁻¹ * coeff n (L ^ j) := by
      refine tsum_congr fun j => ?_
      rw [tsum_mul_left, div_eq_inv_mul, ← (abs_power ha j).2.1, value]
    _ = ∑' n, ∑' j : ℕ, (j.factorial : ℂ)⁻¹ * coeff n (L ^ j) :=
      (exp_double_summable ha).tsum_comm.symm
    _ = partition ζ z := by
      refine tsum_congr fun n => ?_
      rw [exponential_formula ζ z n n le_rfl]
      refine tsum_eq_sum fun j hj => ?_
      have hnj : n < j := by rw [Finset.mem_range] at hj; omega
      rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hl) j) n hnj, mul_zero]

theorem partition_ne_zero (h : Summable (logCoeff ζ z)) : partition ζ z ≠ 0 := by
  rw [← exp_clusterLog ζ z h]
  exact Complex.exp_ne_zero _

end
end PolymerGas.Cluster
