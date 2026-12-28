import PolymerGas.Quantum.Projectors
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace PolymerGas.Quantum
open Matrix
open scoped Matrix.Norms.Operator

noncomputable section

theorem exp_mulVec {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (v : I → ℂ) (z : ℂ)
    (h : A *ᵥ v = z • v) : NormedSpace.exp A *ᵥ v = Complex.exp z • v := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have hc : Continuous (fun M : Matrix I I ℂ => M *ᵥ v) :=
    continuous_id.matrix_mulVec continuous_const
  let f : Matrix I I ℂ →+ (I → ℂ) :=
    { toFun := fun M => M *ᵥ v
      map_zero' := by simp
      map_add' := by intro M N; simp [add_mulVec] }
  have hA := hs.map f hc
  have hz := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  rw [Complex.exp_eq_exp_ℂ]
  calc
    NormedSpace.exp A *ᵥ v = ∑' n, ((Nat.factorial n : ℂ)⁻¹) • (A ^ n *ᵥ v) := by
      convert hA.tsum_eq.symm using 1; simp [f, smul_mulVec]
    _ = ∑' n, (((Nat.factorial n : ℂ)⁻¹) • z ^ n) • v := by
      apply tsum_congr
      intro n
      rw [pow_eigen A v z h, smul_assoc]
    _ = NormedSpace.exp z • v := hz.tsum_eq

end
end PolymerGas.Quantum
