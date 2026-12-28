import PolymerGas.Pressure.LieProduct
import PolymerGas.Pressure.TraceComparison

/-! The real logarithm of a fixed Hermitian box converges for every nonnegative β,
including for boxes cut out of a larger system. The box need not satisfy an activity bound. -/

namespace PolymerGas.Pressure
open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B D : Matrix ι ι ℂ}

variable [Nonempty ι] {A' B' : Matrix ι ι ℂ} {β E : ℝ}
open Filter Topology

def boxTrace (A B : Matrix ι ι ℂ) (β : ℝ) :=
  trace (exp ((-β) • (A+B)))

theorem box_limit (A B : Matrix ι ι ℂ) (β : ℝ) :
    Tendsto (layerTrace A B β) atTop (𝓝 (boxTrace A B β)) := by
  have hc : Continuous (fun X : Matrix ι ι ℂ => X.trace) := continuous_id.matrix_trace
  have hh (X : Matrix ι ι ℂ) (M : ℕ) :
      (M:ℝ)⁻¹ • ((-β) • X) = (-(β/M)) • X := by
    rw [smul_smul,mul_neg,div_eq_inv_mul]
  have hl := lie_product ((-β) • A) ((-β) • B)
  simp only [hh,← smul_add] at hl
  exact (hc.tendsto _).comp hl

theorem box_pos (hβ : 0 ≤ β) (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) :
    0 < (boxTrace A B β).re ∧ (boxTrace A B β).im = 0 := by
  have hl := box_limit A B β
  have hc : Tendsto (fun n => (layerTrace A B β n).re) atTop (𝓝 (boxTrace A B β).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hl
  have hi : Tendsto (fun n => (layerTrace A B β n).im) atTop (𝓝 (boxTrace A B β).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hl
  have he (n : ℕ) : (layerTrace A B β n).im = 0 :=
    (Complex.nonneg_iff.mp (layer_nonneg ha hb β n)).2.symm
  refine ⟨?_,tendsto_nhds_unique hi (by simp_rw [he]; exact tendsto_const_nhds)⟩
  let c := Real.exp (-(β*(‖A‖ + ‖B‖))) * Fintype.card ι
  refine lt_of_lt_of_le (show 0 < c by unfold c; positivity) (ge_of_tendsto hc ?_)
  filter_upwards [eventually_gt_atTop 0] with M hm
  letI : NeZero M := ⟨hm.ne'⟩
  have hh := (trace_comparison hβ M ha hb (IsSelfAdjoint.zero _) (IsSelfAdjoint.zero _)
    (Commute.zero_right _) (Commute.zero_right _) le_rfl).1
  simpa only [c,layer_dimension,sub_zero] using hh

theorem box_log_limit (hβ : 0 ≤ β) (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) :
    Tendsto (fun M => Real.log (layerTrace A B β M).re) atTop
      (𝓝 (Real.log (boxTrace A B β).re)) := by
  exact (Real.continuousAt_log (box_pos hβ ha hb).1.ne').tendsto.comp
    (Complex.continuous_re.continuousAt.tendsto.comp (box_limit A B β))

theorem box_comparison (hβ : 0 ≤ β)
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (ha' : IsSelfAdjoint A') (hb' : IsSelfAdjoint B')
    (hA : Commute A A') (hB : Commute B B') (he : ‖A-A'‖ + ‖B-B'‖ ≤ E) :
    |Real.log (boxTrace A B β).re - Real.log (boxTrace A' B' β).re| ≤ β*E := by
  refine le_of_tendsto ((box_log_limit hβ ha hb).sub (box_log_limit hβ ha' hb')).abs ?_
  filter_upwards [eventually_gt_atTop 0] with M hm
  letI : NeZero M := ⟨hm.ne'⟩
  exact log_comparison hβ M ha hb ha' hb' hA hB he

end
end PolymerGas.Pressure
