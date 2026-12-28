import PolymerGas.Thermal.Probability

namespace PolymerGas.Thermal
open Matrix NormedSpace Quantum Duality Pressure
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}

theorem probability_domination (P : SpatialPair X Y p s)
    (E : Set (X.Col p × X.Col (p+1+1))) {A B : Op N (X.cell (p+1))} {c : ℝ}
    (h : (c • A - B).PosSemidef) :
    probability X p E B ≤ c * probability X p E A := by
  have ht := (h.mul_mul_conjTranspose_same (event X p E)).trace_nonneg
  rw [event_adjoint P, trace_mul_cycle, event_mul P, Set.inter_self] at ht
  have ht' : 0 ≤ (c : ℂ) * trace (event X p E * A) - trace (event X p E * B) := by
    have hh := ht
    simp only [mul_sub, mul_smul_comm, trace_sub, trace_smul] at hh
    simpa using hh
  have hr := (Complex.nonneg_iff.mp ht').1
  simp only [probability] at hr ⊢
  rw [Complex.sub_re, Complex.mul_re] at hr
  simp [Complex.ofReal_re, Complex.ofReal_im] at hr
  exact hr

end
end PolymerGas.Thermal
