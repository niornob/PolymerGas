import PolymerGas.Pressure.TraceComparison
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Independent finite systems have multiplicative traces at every mesh. -/

namespace PolymerGas.Pressure
open Matrix NormedSpace
open scoped Kronecker Matrix.Norms.L2Operator
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def disjointSum (A : Matrix I I ℂ) (B : Matrix J J ℂ) :=
  (A ⊗ₖ (1 : Matrix J J ℂ)) + ((1 : Matrix I I ℂ) ⊗ₖ B)

theorem disjoint_exp (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    exp (disjointSum A B) = (exp A ⊗ₖ exp B) := by
  let L : Matrix I I ℂ →+* Matrix (I × J) (I × J) ℂ :=
    { toFun := fun X => X ⊗ₖ (1 : Matrix J J ℂ)
      map_zero' := zero_kronecker _
      map_one' := one_kronecker_one
      map_add' := fun _ _ => add_kronecker _ _ _
      map_mul' := fun _ _ => by rw [← mul_kronecker_mul,one_mul] }
  let R : Matrix J J ℂ →+* Matrix (I × J) (I × J) ℂ :=
    { toFun := fun X => (1 : Matrix I I ℂ) ⊗ₖ X
      map_zero' := kronecker_zero _
      map_one' := one_kronecker_one
      map_add' := fun _ _ => kronecker_add _ _ _
      map_mul' := fun _ _ => by rw [← mul_kronecker_mul,one_mul] }
  have hl : Continuous L := by
    refine continuous_matrix fun i j => ?_
    exact ((continuous_apply_apply i.1 j.1).mul continuous_const)
  have hr : Continuous R := by
    refine continuous_matrix fun i j => ?_
    exact (continuous_const.mul (continuous_apply_apply i.2 j.2))
  have he (X : Matrix I I ℂ) (Y : Matrix J J ℂ) : L X * R Y = X ⊗ₖ Y := by
    change (X ⊗ₖ (1 : Matrix J J ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ Y) = _
    rw [← mul_kronecker_mul,mul_one,one_mul]
  have hc : Commute (L A) (R B) := by
    rw [Commute,SemiconjBy,he]
    change _ = ((1 : Matrix I I ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix J J ℂ))
    rw [← mul_kronecker_mul,mul_one,one_mul]
  have hh {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
      X ∈ EMetric.ball (0 : Matrix ι ι ℂ) (expSeries ℂ (Matrix ι ι ℂ)).radius := by
    rw [expSeries_radius_eq_top]
    exact edist_lt_top _ _
  change exp (L A + R B) = _
  rw [Matrix.exp_add_of_commute _ _ hc,← map_exp_of_mem_ball L hl A (hh A),
    ← map_exp_of_mem_ball R hr B (hh B),he]

theorem disjoint_trace (A C : Matrix I I ℂ) (B D : Matrix J J ℂ) (β : ℝ) (M : ℕ) :
    layerTrace (disjointSum A B) (disjointSum C D) β M =
      layerTrace A C β M * layerTrace B D β M := by
  have hs (X : Matrix I I ℂ) (Y : Matrix J J ℂ) (t : ℝ) :
      t • disjointSum X Y = disjointSum (t • X) (t • Y) := by
    rw [disjointSum,smul_add,disjointSum,smul_kronecker,kronecker_smul]
  have hp (X : Matrix I I ℂ) (Y : Matrix J J ℂ) : (X ⊗ₖ Y)^M = (X^M) ⊗ₖ (Y^M) := by
    induction M with
    | zero => rw [pow_zero,pow_zero,pow_zero,one_kronecker_one]
    | succ m ih => rw [pow_succ,ih,← mul_kronecker_mul,← pow_succ,← pow_succ]
  unfold layerTrace
  rw [hs,hs,disjoint_exp,disjoint_exp,← mul_kronecker_mul,hp,trace_kronecker]

end
end PolymerGas.Pressure
