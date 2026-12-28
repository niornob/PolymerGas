import PolymerGas.Thermal.SiteSupport
import PolymerGas.Thermal.Density

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] (P : ∀ i, Matrix (X i) (X i) ℂ)

/-- Tensor product in the site configuration basis. -/
def siteProduct : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  Matrix.of fun x y => ∏ i, P i (x i) (y i)

theorem siteProduct_trace (hp : ∀ i, Density (P i)) : trace (siteProduct P) = 1 := by
  have he := Fintype.prod_sum (fun i j => P i j j)
  change (∑ x : ∀ i, X i, ∏ i, P i (x i) (x i)) = 1
  rw [← he]
  exact Finset.prod_eq_one fun i _ => (hp i).2

omit [∀ i, Fintype (X i)] in
theorem siteProduct_split (S : Finset I) :
    ∃ A B, siteProduct P = (A ⊗ₖ B).submatrix (siteSplit X S) (siteSplit X S) := by
  refine ⟨siteProduct (fun i : S => P i), siteProduct (fun i : {i // i ∉ S} => P i), ?_⟩
  ext x y
  simp only [siteProduct,submatrix_apply,kroneckerMap_apply,of_apply]
  convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ S) (fun i => P i (x i) (y i))).symm using 2
  · congr 1
    exact Finset.ext fun i => by simp

end
end PolymerGas.Thermal
