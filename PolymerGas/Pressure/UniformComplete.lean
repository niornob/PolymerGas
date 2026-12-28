import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Complex.Basic

namespace PolymerGas.Pressure

open Filter

noncomputable section

theorem uniform_complete {E : Type} {U : Set E} {f : ℕ → E → ℂ}
    (h : UniformCauchySeqOn f atTop U) :
    ∃ g : E → ℂ, TendstoUniformlyOn f g atTop U := by
  classical
  let g : E → ℂ := fun x =>
    if hx : x ∈ U then
      Classical.choose (cauchySeq_tendsto_of_complete (h.cauchySeq hx))
    else 0
  refine ⟨g, h.tendstoUniformlyOn_of_tendsto ?_⟩
  intro x hx
  simpa only [g, dif_pos hx] using
    (Classical.choose_spec (cauchySeq_tendsto_of_complete (h.cauchySeq hx)))

end
end PolymerGas.Pressure
