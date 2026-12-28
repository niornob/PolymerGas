import PolymerGas.Point.PointPressure
import PolymerGas.Pressure.PointCost
import PolymerGas.Pressure.PointActivity
import PolymerGas.Pressure.DiagonalBound
import PolymerGas.Pressure.Correction
import PolymerGas.Pressure.FiniteTrace

/-! Holomorphy of the electric pressure on a region with a common cluster and remainder estimate. -/

namespace PolymerGas.Pressure
open Point Quantum Cubical Cluster
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
    (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ) (M : ℕ) [NeZero M]

def pointDensity (s : Sources N (Link D L)) :=
  pointPressure β J K (shiftSource s) (clockSource s) M

theorem point_holomorphic {γ ε : ℝ} (hg : 0 < γ) (hu : γ ≤ 1) (hd : 3 ≤ D) (hl : 16 ≤ L)
    {U : Set (Sources N (Link D L))} (ho : IsOpen U) (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a)
    (hc : ∀ s ∈ U, Certified β J K (shiftSource s) (clockSource s) M γ ε) :
    DifferentiableOn ℂ (pointDensity β J K M) U := by
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hf := finite_trace_entire (torus (ZMod N) D L) 0 (↑(β/M : ℝ)) (fun a => J a)
    (fun c => K c) M
  have he (s) (hs : s ∈ U) := point_trace_exp β J K _ _ M hb hj (hc s hs)
  have hh := kp_continuous pointKernel (smallCost γ)
    (fun s : Sources N (Link D L) => smallWeight β J K (shiftSource s) (clockSource s) M)
    (fun x => (point_activity_continuous β J K M x).continuousOn)
    hg (point_cost_floor hg.le hu) (kernel_symmetric hd hl) kernel_norm kernel_diagonal
    (U := U) (fun s hs => small_kp β J K _ _ M hd hl (hc s hs).2.2.1)
  have hr (s) (hs : s ∈ U) : ‖pointRemainder β J K (shiftSource s) (clockSource s) M‖ ≤ 1/2 := by
    have ht := (hc s hs).2.2.2
    exact ht.2.1.trans (ht.2.2.1.trans (hc s hs).2.1)
  have hp := corrected_continuous (A := fun _ => (referenceLog β J K N : ℂ))
    hf.continuous.continuousOn continuousOn_const hh hr he
  refine log_lift_on (pow_ne_zero D hn) ho hf (hp.div_const _) ?_
  intro s hs
  rw [pointDensity,pointPressure,mul_div_cancel₀ _ (pow_ne_zero D hn)]
  exact he s hs

end
end PolymerGas.Pressure
