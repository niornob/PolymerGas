import PolymerGas.Thermal.PinRatio
import PolymerGas.Thermal.RetainedStep
import PolymerGas.Thermal.StepComparison

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Pressure Duality Quantum
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {N p r : ℕ} [NeZero N] {X Y : Cellular (ZMod N)}
    (P : SpatialPair X Y p r) (u : HermitianData X p)
    {β E : ℝ} (hβ : 0 ≤ β) (m : ℕ) [NeZero m]
variable (U : Finset (X.cell (p+1))) (v : (U → ZMod N) → ℂ)
    (hv : star v ⬝ᵥ v = 1)

theorem cleared_commutes (t : ℝ) :
    Commute (stepMatrix (clearRegion u U) t) (localPin (quditSplit N U) v) := by
  obtain ⟨T,hT⟩ := retained_step u U t
  rw [← hT]
  exact pin_commutes _ v T

include hv in
theorem cleared_fraction (t : ℝ) (l : ℕ) :
    (N:ℝ)^U.card * (trace (localPin (quditSplit N U) v *
      stepMatrix (clearRegion u U) t ^ l)).re =
      powerTrace (stepMatrix (clearRegion u U) t) l := by
  obtain ⟨T,hT⟩ := retained_power u U t l
  rw [powerTrace,← hT]
  exact pin_trace_real U v hv T

include P hv hβ in
theorem pin_lower (he : editCost u (clearRegion u U) ≤ E)
    (F : Set (X.Col p × X.Col (p+1+1)))
    (hf : event X p F * localPin (quditSplit N U) v = localPin (quditSplit N U) v) :
    Real.exp (-(2*(β*E))) / (N:ℝ)^U.card ≤
      probability X p F (symState X p u.J u.K u.g u.f β m) := by
  have hc := cleared_commutes u U v (β/m)
  have ht := selected_comparison P u _ hβ m he (localPin_adjoint _ _)
    (localPin_idem _ _ hv) hc
  have h := pin_ratio (powerTrace_pos P u _ (div_nonneg hβ (by positivity)) m)
    (show 0 < (N:ℝ)^U.card from pow_pos (by exact_mod_cast NeZero.pos N) _) (step_comparison P u _ hβ m he)
    ht (cleared_fraction u U v hv (β/m) m)
  refine le_trans ?_ (pin_probability P F hv hf (sym_density P u hβ m).1)
  rw [step_at_mesh,stepState,real_trace_ratio _ ((step_psd P u _).pow _)]
  exact h

end
end PolymerGas.Thermal
