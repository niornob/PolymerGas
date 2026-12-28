import PolymerGas.Pressure.QuantumAnalytic
import PolymerGas.Pressure.FiniteTrace
import PolymerGas.Pressure.SourceCompact

/-! On a fixed finite system the transfer trace converges uniformly on each closed source ball. -/

namespace PolymerGas.Pressure
open Filter Topology
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ) (β : ℝ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)

def trotterFamily (M : ℕ) :=
  finiteTrace X p (↑(β/M : ℝ)) J K M

def quantumFamily (s : Sources N (X.cell (p+1))) :=
  quantumTrace X p β J K (shiftSource s) (clockSource s)

theorem closed_trace_limit {r : ℝ} (hr : 0 ≤ r) :
    TendstoUniformlyOn (trotterFamily X p β J K) (quantumFamily X p β J K) atTop
      (Metric.closedBall 0 r) := by
  let S := Metric.closedBall (0 : Sources N (X.cell (p+1))) r
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (source_compact r)
  letI : Nonempty S := ⟨⟨0,Metric.mem_closedBall_self hr⟩⟩
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  exact uniform_quantum_trace X p β J K (fun t : S => t.val) continuous_subtype_val

end
end PolymerGas.Pressure
