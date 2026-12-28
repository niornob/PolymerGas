import PolymerGas.Thermal.OutsideTrace

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open NormedSpace
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] (e : I ≃ A × B)

def outsideHom : Matrix B B ℂ →+* Matrix I I ℂ where
  toFun := outsideLift e
  map_zero' := by simp [outsideLift]
  map_one' := by rw [outsideLift,one_kronecker_one,submatrix_one_equiv]
  map_add' := by intro T S; rw [outsideLift,kronecker_add,submatrix_add]; rfl
  map_mul' := by
    intro T S
    rw [outsideLift,outsideLift,outsideLift,submatrix_mul_equiv,← mul_kronecker_mul,one_mul]

theorem outsideHom_apply (T : Matrix B B ℂ) : outsideHom e T = outsideLift e T := rfl

theorem outsideHom_smul (z : ℂ) (T : Matrix B B ℂ) :
    outsideHom e (z • T) = z • outsideHom e T := by
  rw [outsideHom_apply,outsideHom_apply,outsideLift,outsideLift,kronecker_smul]
  rfl

theorem outsideHom_continuous : Continuous (outsideHom e) := by
  refine continuous_matrix fun i j => ?_
  simp only [outsideHom_apply,outsideLift,submatrix_apply,kroneckerMap_apply]
  exact continuous_const.mul (continuous_apply_apply _ _)

theorem outsideHom_exp (T : Matrix B B ℂ) :
    outsideHom e (exp T) = exp (outsideHom e T) := by
  have h : T ∈ EMetric.ball (0 : Matrix B B ℂ) (expSeries ℂ (Matrix B B ℂ)).radius := by
    rw [expSeries_radius_eq_top]
    exact edist_lt_top _ _
  exact map_exp_of_mem_ball _ (outsideHom_continuous e) T h

end
end PolymerGas.Thermal
