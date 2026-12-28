import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order

namespace PolymerGas.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local instance matrixCStarAlgebra : CStarAlgebra (Matrix ι ι ℂ) where
  toNormedRing := inferInstance
  toStarRing := inferInstance
  toCompleteSpace := inferInstance
  toCStarRing := Matrix.instCStarRing
  toNormedAlgebra := inferInstance
  toStarModule := inferInstance

/-- The trace norm of a finite complex matrix, defined by tracing its CFC absolute value. -/
def traceNorm (A : Matrix ι ι ℂ) : ℝ := (Matrix.trace (CFC.abs A)).re

@[simp] theorem traceNorm_zero : traceNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [traceNorm]

theorem continuous_traceNorm : Continuous (traceNorm (ι := ι)) := by
  unfold traceNorm
  have htrace : Continuous (fun A : Matrix ι ι ℂ => Matrix.trace A) := continuous_id.matrix_trace
  exact Complex.continuous_re.comp (htrace.comp CFC.continuous_abs)

end

end PolymerGas.Thermal
