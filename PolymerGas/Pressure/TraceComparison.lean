import PolymerGas.Pressure.TwoLayers

/-! The Hermitian trace comparison and its logarithmic form, uniform in the mesh. -/

namespace PolymerGas.Pressure
open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B D : Matrix ι ι ℂ}

variable [Nonempty ι] {A' B' : Matrix ι ι ℂ} {β E : ℝ}

theorem trace_comparison (hβ : 0 ≤ β) (M : ℕ) [NeZero M]
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (ha' : IsSelfAdjoint A') (hb' : IsSelfAdjoint B')
    (hA : Commute A A') (hB : Commute B B') (he : ‖A-A'‖ + ‖B-B'‖ ≤ E) :
    Real.exp (-(β*E)) * (layerTrace A' B' β M).re ≤ (layerTrace A B β M).re ∧
    (layerTrace A B β M).re ≤ Real.exp (β*E) * (layerTrace A' B' β M).re := by
  refine ⟨?_,layer_trace_upper hβ M ha hb ha' hb' hA hB he⟩
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact layer_trace_upper hβ M ha' hb' ha hb hA.symm hB.symm
    (by rwa [norm_sub_rev A',norm_sub_rev B'])

omit [Nonempty ι] in
theorem layer_dimension (β : ℝ) (M : ℕ) :
    (layerTrace (0 : Matrix ι ι ℂ) 0 β M).re = Fintype.card ι := by
  simp [layerTrace]

theorem layer_pos (hβ : 0 ≤ β) (M : ℕ) [NeZero M] (ha : IsSelfAdjoint A)
    (hb : IsSelfAdjoint B) : 0 < (layerTrace A B β M).re := by
  have hh := (trace_comparison hβ M ha hb (IsSelfAdjoint.zero _) (IsSelfAdjoint.zero _)
    (Commute.zero_right _) (Commute.zero_right _) le_rfl).1
  rw [layer_dimension] at hh
  exact lt_of_lt_of_le (by positivity) hh

theorem log_comparison (hβ : 0 ≤ β) (M : ℕ) [NeZero M]
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (ha' : IsSelfAdjoint A') (hb' : IsSelfAdjoint B')
    (hA : Commute A A') (hB : Commute B B') (he : ‖A-A'‖ + ‖B-B'‖ ≤ E) :
    |Real.log (layerTrace A B β M).re - Real.log (layerTrace A' B' β M).re| ≤ β*E := by
  have hx := layer_pos hβ M ha hb
  have hy := layer_pos hβ M ha' hb'
  obtain ⟨hu,hv⟩ := trace_comparison hβ M ha hb ha' hb' hA hB he
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hy) hu
  have hr := Real.log_le_log hx hv
  rw [Real.log_mul (Real.exp_pos _).ne' hy.ne',Real.log_exp] at hl hr
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr hr,by linarith⟩

theorem log_dimension (hβ : 0 ≤ β) (M : ℕ) [NeZero M] (ha : IsSelfAdjoint A)
    (hb : IsSelfAdjoint B) :
    |Real.log (layerTrace A B β M).re - Real.log (Fintype.card ι)| ≤ β*(‖A‖ + ‖B‖) := by
  simpa only [layer_dimension,sub_zero] using log_comparison hβ M ha hb
    (IsSelfAdjoint.zero _) (IsSelfAdjoint.zero _) (Commute.zero_right _) (Commute.zero_right _) le_rfl

end
end PolymerGas.Pressure
