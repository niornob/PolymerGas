import PolymerGas.Pressure.Sources
import Mathlib.Analysis.RCLike.Lemmas

namespace PolymerGas.Pressure

open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I]

/-- Source balls are compact because the source space has finitely many complex coordinates. -/
theorem source_compact (r : ℝ) :
    IsCompact (Metric.closedBall (0 : Sources N I) r) := by
  letI : FiniteDimensional ℝ (Sources N I) := by
    unfold Sources SiteModes
    infer_instance
  exact ProperSpace.isCompact_closedBall _ _

end
end PolymerGas.Pressure
