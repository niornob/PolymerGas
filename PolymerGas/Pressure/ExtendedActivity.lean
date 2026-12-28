import PolymerGas.Activity.TraceWeights
import PolymerGas.Pressure.NormalizedModes

/-! On every admissible source ball the two finite activity arrays vary continuously. -/

namespace PolymerGas.Pressure
open Activity Gas Quantum Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N M m D L k : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {q : ℤ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
variable (J : (torus (ZMod N) D L).cell ((k:ℤ)+1) → ℝ) (K : (torus (ZMod N) D L).cell ((k:ℤ)+1+1+1) → ℝ)
variable {τ r : ℝ} {U : Set (Sources N ((torus (ZMod N) D L).cell ((k:ℤ)+1+1)))}

theorem electric_continuous (ht : 0 ≤ τ) (hq : Real.exp (τ*r)-1 ≤ 1/2)
    (hs : ∀ s ∈ U, ∀ b, ∑ j, ‖clockSource s b j‖ ≤ r) (x : Electric T N D L k) :
    ContinuousOn (fun s => traceE τ J (clockSource s) x) U := by
  unfold traceE rawTraceE weight
  apply continuousOn_finset_prod
  rintro (b | a) _
  · simp only [Trace.V,Sum.elim_inl]
    exact clock_ratio ht hq hs b.2 (x.val (.inl b))
  · simp only [Trace.V,Sum.elim_inr]
    exact continuousOn_const

theorem magnetic_continuous (ht : 0 ≤ τ) (hq : Real.exp (τ*r)-1 ≤ 1/2)
    (hs : ∀ s ∈ U, ∀ b, ∑ j, ‖shiftSource s b j‖ ≤ r) (y : Magnetic T N D L q) :
    ContinuousOn (fun s => traceM h τ K (shiftSource s) y) U := by
  unfold traceM rawTraceM weight
  apply continuousOn_finset_prod
  rintro (a | b) _
  · simp only [Trace.W,Sum.elim_inl]
    exact continuousOn_const
  · simp only [Trace.W,Sum.elim_inr]
    exact shift_ratio ht hq hs (k+1) b.2 (unpair h y.val (.inr b))

end
end PolymerGas.Pressure
