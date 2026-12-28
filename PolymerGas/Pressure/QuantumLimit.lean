import PolymerGas.Pressure.LieProduct
import PolymerGas.Quantum.Kernels

/-! The two noncommuting transfer factors converge to the exponential of the sum at fixed volume. -/

namespace PolymerGas.Pressure
open Filter Topology Quantum
open scoped Classical Matrix.Norms.Operator
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ) (β : ℝ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) (g f : X.cell (p+1) → ZMod N → ℂ)

def quantumTrace := Matrix.trace (NormedSpace.exp
  ((-(β:ℂ)) • (Hz X p K f + Hx X p J g)))

omit [NeZero N] in
theorem real_step_smul (n : ℕ) (A : Op N (X.cell (p+1))) :
    (n:ℝ)⁻¹ • ((-(β:ℂ)) • A) = (-(↑(β/n : ℝ) : ℂ)) • A := by
  rw [← smul_assoc,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_div,
    mul_neg,div_eq_inv_mul]

theorem transfer_limit :
    Tendsto (fun n : ℕ => transfer X p (↑(β/n : ℝ)) J K g f ^ n) atTop
      (𝓝 (NormedSpace.exp ((-(β:ℂ)) • (Hz X p K f + Hx X p J g)))) := by
  rw [smul_add]
  simpa only [real_step_smul X p β,transfer] using lie_product ((-(β:ℂ)) • Hz X p K f) ((-(β:ℂ)) • Hx X p J g)

theorem quantum_trace_limit :
    Tendsto (fun n : ℕ => Matrix.trace (transfer X p (↑(β/n : ℝ)) J K g f ^ n))
      atTop (𝓝 (quantumTrace X p β J K g f)) := by
  have hc : Continuous (fun A : Op N (X.cell (p+1)) => Matrix.trace A) :=
    continuous_id.matrix_trace
  exact (hc.tendsto _).comp (transfer_limit X p β J K g f)

theorem quantum_lower_bound {c : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, Real.exp (-c) ≤
      ‖Matrix.trace (transfer X p (↑(β/n : ℝ)) J K g f ^ n)‖) :
    Real.exp (-c) ≤ ‖quantumTrace X p β J K g f‖ ∧ quantumTrace X p β J K g f ≠ 0 := by
  have hl := ge_of_tendsto (quantum_trace_limit X p β J K g f).norm h
  exact ⟨hl,norm_pos_iff.mp ((Real.exp_pos _).trans_le hl)⟩

end
end PolymerGas.Pressure
