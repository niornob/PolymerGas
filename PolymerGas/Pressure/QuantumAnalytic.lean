import PolymerGas.Pressure.UniformQuantum

/-! The limiting trace is entire in all nonconstant source modes. -/

namespace PolymerGas.Pressure
open Quantum
open scoped Classical Matrix.Norms.Operator
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ) (β : ℝ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)

theorem quantum_trace_entire :
    Differentiable ℂ (fun s : Sources N (X.cell (p+1)) =>
      quantumTrace X p β J K (shiftSource s) (clockSource s)) := by
  have hx : Differentiable ℂ (fun s : Sources N (X.cell (p+1)) => Hz X p K (clockSource s)) := by
    unfold Hz hamiltonian
    refine (differentiable_const _).sub (Differentiable.fun_sum (fun b _ =>
      Differentiable.fun_sum (fun j _ => ?_)))
    exact (source_mode Sum.inr b j).smul (differentiable_const _)
  have hy : Differentiable ℂ (fun s : Sources N (X.cell (p+1)) => Hx X p J (shiftSource s)) := by
    unfold Hx hamiltonian
    refine (differentiable_const _).sub (Differentiable.fun_sum (fun b _ =>
      Differentiable.fun_sum (fun j _ => ?_)))
    exact (source_mode Sum.inl b j).smul (differentiable_const _)
  have he : Differentiable ℂ (NormedSpace.exp : Op N (X.cell (p+1)) → _) :=
    fun a => (NormedSpace.exp_analytic (𝕂 := ℂ) a).differentiableAt
  let tr : Op N (X.cell (p+1)) →L[ℂ] ℂ :=
    ⟨Matrix.traceLinearMap _ ℂ ℂ,continuous_id.matrix_trace⟩
  exact tr.differentiable.comp (he.comp ((differentiable_const (-(β:ℂ))).smul (hx.add hy)))

end
end PolymerGas.Pressure
