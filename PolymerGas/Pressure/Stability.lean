import PolymerGas.Pressure.VolumeBounds
import PolymerGas.Pressure.MeshRegular

namespace PolymerGas.Pressure
open Filter Topology Metric
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A single branch, cost and radius for finite and infinite mesh. -/
structure RegularPressure (v C R : ℝ) (Z P : E → ℂ) : Prop where
  branch : MeshBound (closedBall 0 R) 0 v C Z P
  analytic : DifferentiableOn ℂ P (ball 0 R)
  nonzero : ∀ x ∈ closedBall 0 R, Z x ≠ 0 ∧ Real.exp (-(v*C)) ≤ ‖Z x‖

structure Stability (v C R : ℝ) (m : ℕ) (F : ℕ → E → ℂ) (Z : E → ℂ)
    (P : ℕ → E → ℂ) : Prop where
  finite : ∀ M ≥ m, RegularPressure v C R (F M) (P M)
  traces : TendstoUniformlyOn F Z atTop (closedBall 0 R)
  pressures : TendstoUniformlyOn P (infinitePressure P) atTop (closedBall 0 R)
  quantum : RegularPressure v C R Z (infinitePressure P)

omit [NormedSpace ℂ E] in
theorem VolumeBounds.shrink {v C r R : ℝ} {m : ℕ} {F P : ℕ → E → ℂ}
    (h : VolumeBounds v C R m F P) (hr : r ≤ R) : VolumeBounds v C r m F P := by
  intro M hm
  have ha := h M hm
  exact ⟨ha.1.mono (closedBall_subset_closedBall hr),ha.2.1,
    fun x hx => ha.2.2 x (closedBall_subset_closedBall hr hx)⟩

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ) (β : ℝ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)

theorem volume_stability {m L D : ℕ} [NeZero L] {R C : ℝ} (hr : 0 ≤ R)
    {P : ℕ → Sources N (X.cell (p+1)) → ℂ}
    (h : VolumeBounds ((L:ℝ)^D) C R m (trotterFamily X p β J K) P) :
    Stability ((L:ℝ)^D) C R m (trotterFamily X p β J K) (quantumFamily X p β J K) P := by
  have hv : 1 ≤ (L:ℝ)^D := one_le_pow₀ (by exact_mod_cast NeZero.pos L)
  have hq := VolumeBounds.quantum X p β J K hr h
  refine ⟨?_,closed_trace_limit X p β J K hr,hq.1,hq.2.1,hq.2.2,?_⟩
  · intro M hm
    have hh := (h M hm).regular hv (finite_trace_entire X p (↑(β/M : ℝ)) J K M)
    exact ⟨h M hm,hh.1,hh.2⟩
  · exact (hq.2.1.regular hv (quantum_trace_entire X p β J K)).2

end
end PolymerGas.Pressure
