import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! A commuting deletion in one Hermitian layer costs at most an exponential
of the operator norm of the deleted part. -/

namespace PolymerGas.Pressure
open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B D : Matrix ι ι ℂ}

theorem layer_cap [Nonempty ι] {c : ℝ} (hd : IsSelfAdjoint D) (hc : ‖D‖ ≤ c) :
    exp D ≤ Real.exp c • (1 : Matrix ι ι ℂ) := by
  rw [← CFC.real_exp_eq_normedSpace_exp hd,← Algebra.algebraMap_eq_smul_one]
  refine cfc_le_algebraMap _ _ _ (fun x hx => Real.exp_le_exp.mpr ?_)
  exact (Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem hx).trans hc)

theorem layer_upper [Nonempty ι] {c : ℝ} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hab : Commute A B) (hc : ‖A-B‖ ≤ c) : exp A ≤ Real.exp c • exp B := by
  have hh := layer_cap (ha.sub hb) hc
  have hd := hab.symm.sub_right (Commute.refl B)
  have hm := ((Commute.one_right (exp B)).smul_right (Real.exp c)).sub_right hd.exp
  have hp := hm.mul_nonneg hb.exp_nonneg (sub_nonneg.mpr hh)
  rw [mul_sub,mul_smul_comm,mul_one,← Matrix.exp_add_of_commute _ _ hd,
    add_sub_cancel] at hp
  exact sub_nonneg.mp hp

end
end PolymerGas.Pressure
