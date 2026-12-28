import PolymerGas.Pressure.Family
import PolymerGas.Pressure.PointSeries

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster Cubical Point Quantum
open scoped Classical
noncomputable section

variable {N D p : ℕ} [NeZero N]

def pointFamily (β A B U : ℝ) : PressureFamily N D 0 1 where
  allowed _ _ J K := (∀ a, 0 ≤ J a) ∧ (∀ a, J a ≤ B) ∧ (∀ c, A ≤ K c) ∧ (∀ c, K c ≤ U)
  repeats _ _ _ _ _ _ h :=
    ⟨fun _ => h.1 _,fun _ => h.2.1 _,fun _ => h.2.2.1 _,fun _ => h.2.2.2 _⟩
  density _ _ J K M _ _ := pointDensity β J K M
  series _ _ J K M _ _ := pointSeries β J K M

theorem point_stability {β A B U s : ℝ} (hb : 0 < β) (ha : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    Thermodynamic (pointFamily (N := N) (D := D) β A B U) β s := by
  obtain ⟨r,hr,h'⟩ := hybrid_room hb hs h
  have hr₀ := hs.trans hr.le
  obtain ⟨R,hR,hv⟩ := eventually_point_volumes (U := U) hb ha hB hr₀ h'
  refine assemble_pressure _ (B := smallCostPerCell N D β A B r)
    (C := pointPressureCost N D β A B U R) (r := D-2) (by have := h.dimension; omega) hb.le hs hr (tilt_range h.ratio.1 h.ratio.2).1 ?_
  filter_upwards [hv,point_series_eventually hb.le ha hB hr₀ h'] with L hl he
  intro _ J K hJK
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hJK
  refine ⟨volume_stability _ _ _ _ _ hr₀ ((hl J K h₁ h₂ h₃ h₄).shrink hR.le),?_⟩
  intro M _ hm
  rw [PressureFamily.finite,meshes_apply _ hm]
  exact he J K h₁ h₂ h₃ M

end
end PolymerGas.Pressure
