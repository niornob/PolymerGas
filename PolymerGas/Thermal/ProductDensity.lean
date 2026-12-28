import PolymerGas.Thermal.SiteProduct

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (P : ∀ i, Matrix (X i) (X i) ℂ)

omit [∀ i, DecidableEq (X i)] in
theorem siteProduct_gram :
    siteProduct (fun i => (P i)ᴴ * P i) = (siteProduct P)ᴴ * siteProduct P := by
  ext x y
  simp only [siteProduct,of_apply,mul_apply,conjTranspose_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib,star_prod]

theorem siteProduct_density (hp : ∀ i, Density (P i)) : Density (siteProduct P) := by
  refine ⟨?_,siteProduct_trace P hp⟩
  have h (i : I) : ∃ T, P i = Tᴴ * T :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hp i).1.nonneg
  choose T hT using h
  rw [show P = fun i => (T i)ᴴ * T i from funext hT,siteProduct_gram]
  exact posSemidef_conjTranspose_mul_self _

theorem basis_density {J : Type} [Fintype J] [DecidableEq J] (a : J) :
    Density (vecMulVec (Pi.single a (1:ℂ)) (star (Pi.single a (1:ℂ)))) := by
  refine ⟨posSemidef_vecMulVec_self_star _,?_⟩
  rw [trace_vecMulVec]
  simp [dotProduct,Pi.single_apply]

end
end PolymerGas.Thermal
