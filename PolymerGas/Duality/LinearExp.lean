import PolymerGas.Quantum.Exponential

namespace PolymerGas.Duality
open Matrix
open scoped Matrix.Norms.Operator

noncomputable section

theorem linear_exp {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (D : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (h : ∀ A n, D (A ^ (n : ℕ)) = D A ^ n) (A : Matrix I I ℂ) :
    D (NormedSpace.exp A) = NormedSpace.exp (D A) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have hc : Continuous D := D.continuous_of_finiteDimensional
  have hm := hs.map D hc
  calc
    D (NormedSpace.exp A) = ∑' n, ((Nat.factorial n : ℂ)⁻¹) • D (A ^ n) := by
      convert hm.tsum_eq.symm using 1; simp only [Function.comp_apply, map_smul]
    _ = ∑' n, ((Nat.factorial n : ℂ)⁻¹) • (D A ^ n) := by
      apply tsum_congr
      intro n
      rw [h A n]
    _ = NormedSpace.exp (D A) := by
      exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (D A)).tsum_eq

end
end PolymerGas.Duality