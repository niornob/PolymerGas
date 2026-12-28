import PolymerGas.Thermal.TraceWitness

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A finite spectrum makes the positive spectral cut continuous there,
even when zero is an eigenvalue. -/
theorem positive_test (D : Matrix I I ℂ) (hD : Dᴴ = D) :
    ∃ Q : Matrix I I ℂ, Qᴴ = Q ∧ Q * Q = Q ∧ Q * D = D⁺ := by
  let f : ℝ → ℝ := fun x => if 0 < x then 1 else 0
  have hf : ContinuousOn f (spectrum ℝ D) := D.finite_real_spectrum.continuousOn f
  have h : IsSelfAdjoint D := hD
  have hq : 0 ≤ cfc f D := cfc_nonneg fun x _ => by unfold f; split <;> norm_num
  refine ⟨cfc f D, (Matrix.nonneg_iff_posSemidef.mp hq).1.eq,?_,?_⟩
  · rw [← cfc_mul f f D hf hf]
    apply cfc_congr
    intro x _
    simp only [f]
    split <;> simp
  · have he := cfc_mul f (id : ℝ → ℝ) D hf
    rw [cfc_id ℝ D h] at he
    rw [← he,CFC.posPart_def,cfcₙ_eq_cfc]
    apply cfc_congr
    intro x _
    simp only [id_eq,f]
    split
    · rename_i hx
      rw [one_mul,posPart_eq_self.mpr hx.le]
    · rename_i hx
      rw [zero_mul,posPart_eq_zero.mpr (not_lt.mp hx)]

end
end PolymerGas.Thermal
