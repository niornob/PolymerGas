import PolymerGas.Thermal.Density
import Mathlib.Analysis.Matrix.PosDef

/-! Use the same eigenbasis at both powers. All traces below are
unnormalized and include each eigenvalue with its multiplicity. -/

namespace PolymerGas.Thermal
open Matrix Unitary
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (h : A.PosSemidef) (n : ℕ)

def spectralSum (x : I → ℝ) (n : ℕ) := ∑ i, x i ^ n

theorem spectral_power :
    A ^ n = conjStarAlgAut ℂ _ h.1.eigenvectorUnitary
      (diagonal (fun i => ((h.1.eigenvalues i ^ n : ℝ) : ℂ))) := by
  conv_lhs => rw [h.1.spectral_theorem]
  rw [← map_pow,diagonal_pow]
  congr 2
  funext i
  simp [Function.comp_def]

theorem spectral_trace :
    trace (A ^ n) = (spectralSum h.1.eigenvalues n : ℂ) := by
  rw [spectral_power h,conjStarAlgAut_apply,trace_mul_comm,← mul_assoc,
    coe_star_mul_self,one_mul,trace_diagonal]
  simp [spectralSum]

theorem spectral_normalize :
    normalize (A ^ n) = conjStarAlgAut ℂ _ h.1.eigenvectorUnitary
      (diagonal fun i => ↑(h.1.eigenvalues i ^ n / spectralSum h.1.eigenvalues n)) := by
  rw [normalize,spectral_trace h,spectral_power h,← map_smul,← diagonal_smul]
  congr 2
  funext i
  simp [div_eq_mul_inv,mul_comm]

theorem spectral_scale (U : unitary (Matrix I I ℂ)) (x y : I → ℝ) (c : ℝ)
    (hle : ∀ i, y i ≤ c * x i) :
    (c • conjStarAlgAut ℂ _ U (diagonal fun i => (x i : ℂ)) -
      conjStarAlgAut ℂ _ U (diagonal fun i => (y i : ℂ))).PosSemidef := by
  rw [← Complex.coe_smul,← map_smul,← map_sub,← diagonal_smul,diagonal_sub,
    conjStarAlgAut_apply]
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [posSemidef_diagonal_iff]
  intro i
  simp only [Pi.smul_apply,smul_eq_mul,← Complex.ofReal_mul,← Complex.ofReal_sub]
  exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hle i),rfl⟩

end
end PolymerGas.Thermal
