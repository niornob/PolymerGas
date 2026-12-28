import PolymerGas.Pressure.MeshLimit
import PolymerGas.Pressure.UniformComplete
import PolymerGas.Pressure.LogLift
import Mathlib.Analysis.Convex.Topology

/-! A canonical pressure at infinite mesh, with the finite normalization inherited at the origin. -/

namespace PolymerGas.Pressure
open Filter Topology
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def infinitePressure (P : ℕ → E → ℂ) (s : E) := limUnder atTop (fun n => P n s)

def QuantumPressure (v C r : ℝ) (Z : E → ℂ) (P : ℕ → E → ℂ) : Prop :=
  TendstoUniformlyOn P (infinitePressure P) atTop (Metric.closedBall 0 r) ∧
  MeshBound (Metric.closedBall 0 r) 0 v C Z (infinitePressure P) ∧
  DifferentiableOn ℂ (infinitePressure P) (Metric.ball 0 r)

theorem pressure_limit {F P : ℕ → E → ℂ} {Z : E → ℂ} {v C r : ℝ} (hv : 1 ≤ v)
    (hr : 0 ≤ r) (hz : Differentiable ℂ Z)
    (hf : TendstoUniformlyOn F Z atTop (Metric.closedBall 0 r))
    (hp : ∀ᶠ n in atTop, MeshBound (Metric.closedBall 0 r) 0 v C (F n) (P n)) :
    QuantumPressure v C r Z P := by
  have ho : (0:E) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr
  have hu := (convex_closedBall (0:E) r).isPreconnected
  obtain ⟨Q,hq⟩ := uniform_complete (pressure_cauchy hu ho hv hp hf.uniformCauchySeqOn)
  have hc : TendstoUniformlyOn P (infinitePressure P) atTop (Metric.closedBall 0 r) :=
    hq.congr_right (fun _ hs => (hq.tendsto_at hs).limUnder_eq.symm)
  have hm := mesh_bound_limit ho hp hf hc
  have hn : (v:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hv).ne'
  exact ⟨hc,hm,log_lift_on hn Metric.isOpen_ball hz (hm.1.mono Metric.ball_subset_closedBall)
    (fun s hs => (hm.2.2 s (Metric.ball_subset_closedBall hs)).1)⟩

theorem QuantumPressure.nonzero {P : ℕ → E → ℂ} {Z : E → ℂ} {v C r : ℝ}
    (h : QuantumPressure v C r Z P) {s : E} (hs : ‖s‖ ≤ r) : Z s ≠ 0 := by
  rw [← (h.2.1.2.2 s (by simpa using hs : s ∈ Metric.closedBall 0 r)).1]
  exact Complex.exp_ne_zero _

end
end PolymerGas.Pressure
