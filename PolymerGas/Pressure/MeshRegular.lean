import PolymerGas.Pressure.MeshGap
import PolymerGas.Pressure.LogLift

namespace PolymerGas.Pressure

theorem MeshBound.regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F P : E → ℂ} {r v C : ℝ}
    (h : MeshBound (Metric.closedBall 0 r) 0 v C F P) (hv : 1 ≤ v)
    (hf : Differentiable ℂ F) :
    DifferentiableOn ℂ P (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.closedBall 0 r,
        F x ≠ 0 ∧ Real.exp (-(v * C)) ≤ ‖F x‖ := by
  constructor
  · apply log_lift_on (E := E) (U := Metric.ball 0 r)
      (v := (v : ℂ)) ?_ Metric.isOpen_ball hf ?_ ?_
    · exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hv))
    · exact h.1.mono Metric.ball_subset_closedBall
    · intro x hx
      exact (h.2.2 x (Metric.ball_subset_closedBall hx)).1
  · intro x hx
    constructor
    · have he := (h.2.2 x hx).1
      intro hzero
      rw [hzero] at he
      simp at he
    · exact h.lower hv x hx

end PolymerGas.Pressure
