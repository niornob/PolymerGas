import PolymerGas.Pressure.LayerOrder
import PolymerGas.Pressure.StepsOrder

/-! The two commuting-within-layer costs add in the exponent.
The two layers themselves can be noncommuting. -/

namespace PolymerGas.Pressure
open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B D : Matrix ι ι ℂ}

variable [Nonempty ι] {A' B' : Matrix ι ι ℂ}

theorem two_layer_upper {c d : ℝ} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (ha' : IsSelfAdjoint A') (hb' : IsSelfAdjoint B')
    (hA : Commute A A') (hB : Commute B B') (hc : ‖A-A'‖ ≤ c) (hd : ‖B-B'‖ ≤ d)
    (n : ℕ) :
    ((exp A * exp B)^n).trace.re ≤
      Real.exp (n*(c+d)) * ((exp A' * exp B')^n).trace.re := by
  have hx := steps_cost ha.exp_nonneg.posSemidef hb.exp_nonneg.posSemidef
    (layer_upper ha ha' hA hc) n
  have hy := steps_cost hb.exp_nonneg.posSemidef ha'.exp_nonneg.posSemidef
    (layer_upper hb hb' hB hd) n
  rw [swap_steps,swap_steps (exp B')] at hy
  rw [mul_add,Real.exp_add,mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le)

def layerTrace (A B : Matrix ι ι ℂ) (β : ℝ) (M : ℕ) :=
  ((exp ((-(β/M)) • A) * exp ((-(β/M)) • B))^M).trace

omit [Nonempty ι] in
theorem layer_nonneg (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (β : ℝ) (M : ℕ) :
    0 ≤ layerTrace A B β M := by
  have h : IsSelfAdjoint (-(β/M)) := by simp [IsSelfAdjoint]
  exact steps_nonneg (h.smul ha).exp_nonneg.posSemidef (h.smul hb).exp_nonneg.posSemidef M

theorem layer_trace_upper {β E : ℝ} (hβ : 0 ≤ β) (M : ℕ) [NeZero M]
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (ha' : IsSelfAdjoint A') (hb' : IsSelfAdjoint B')
    (hA : Commute A A') (hB : Commute B B') (he : ‖A-A'‖ + ‖B-B'‖ ≤ E) :
    (layerTrace A B β M).re ≤ Real.exp (β*E) * (layerTrace A' B' β M).re := by
  let t := -(β/M)
  have ht : IsSelfAdjoint t := by simp [t,IsSelfAdjoint]
  have hx := two_layer_upper (ht.smul ha) (ht.smul hb) (ht.smul ha') (ht.smul hb')
    ((hA.smul_left t).smul_right t) ((hB.smul_left t).smul_right t) le_rfl le_rfl M
  refine hx.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Complex.nonneg_iff.mp (layer_nonneg ha' hb' β M)).1)
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [← smul_sub,← smul_sub,norm_smul,norm_smul,← mul_add,← mul_assoc]
  have htt : (M:ℝ) * ‖t‖ = β := by
    rw [show t = -(β/M) from rfl,norm_neg,Real.norm_of_nonneg (by positivity),mul_div_cancel₀ _ hm]
  rw [htt]
  exact mul_le_mul_of_nonneg_left he hβ

end
end PolymerGas.Pressure
