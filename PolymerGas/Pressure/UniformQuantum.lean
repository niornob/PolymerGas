import PolymerGas.Pressure.QuantumLimit
import PolymerGas.Pressure.UniformLie
import PolymerGas.Pressure.ModeAnalytic

/-! Uniform convergence of the neutral transfer trace on every compact family of sources. -/

namespace PolymerGas.Pressure
open Filter Topology Quantum
open scoped Classical Matrix.Norms.Operator
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ) (β : ℝ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
    {S : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S]

theorem uniform_quantum_trace (u : S → Sources N (X.cell (p+1))) (hu : Continuous u) :
    TendstoUniformly (fun (n : ℕ) s => Matrix.trace
      (transfer X p (↑(β/n : ℝ)) J K (shiftSource (u s)) (clockSource (u s)) ^ n))
      (fun s => quantumTrace X p β J K (shiftSource (u s)) (clockSource (u s))) atTop := by
  have hx : Continuous (fun s => (-(β:ℂ)) • Hz X p K (clockSource (u s))) := by
    unfold Hz hamiltonian
    refine continuous_const.smul (continuous_const.sub (continuous_finset_sum _ fun b _ =>
      continuous_finset_sum _ fun j _ => ?_))
    exact ((source_mode Sum.inr b j).continuous.comp hu).smul continuous_const
  have hy : Continuous (fun s => (-(β:ℂ)) • Hx X p J (shiftSource (u s))) := by
    unfold Hx hamiltonian
    refine continuous_const.smul (continuous_const.sub (continuous_finset_sum _ fun b _ =>
      continuous_finset_sum _ fun j _ => ?_))
    exact ((source_mode Sum.inl b j).continuous.comp hu).smul continuous_const
  have hc : Continuous (fun A : Op N (X.cell (p+1)) => Matrix.trace A) :=
    continuous_id.matrix_trace
  have ht : UniformContinuous (fun A : Op N (X.cell (p+1)) => Matrix.trace A) :=
    uniformContinuous_of_continuousAt_zero (Matrix.traceAddMonoidHom _ ℂ) hc.continuousAt
  simpa only [Function.comp_def,real_step_smul X p β,transfer,quantumTrace,smul_add] using
    ht.comp_tendstoUniformly (uniform_lie _ _ hx hy)

end
end PolymerGas.Pressure
