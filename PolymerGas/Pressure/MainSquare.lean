import PolymerGas.Pressure.Family
import PolymerGas.Pressure.SquareSeries

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster Cubical Point Quantum
open scoped Classical
noncomputable section

variable {N D p : ℕ} [NeZero N]

def squareFamily (β B : ℝ) : PressureFamily N 2 0 1 where
  allowed _ _ J K := (∀ a, 0 ≤ J a) ∧ (∀ a, J a ≤ B) ∧ (∀ c, 0 ≤ K c) ∧ (∀ c, K c ≤ B)
  repeats _ _ _ _ _ _ h :=
    ⟨fun _ => h.1 _,fun _ => h.2.1 _,fun _ => h.2.2.1 _,fun _ => h.2.2.2 _⟩
  density _ _ J K M _ _ := squareDensity β J K M
  series _ _ J K M _ _ := squareSeries β J K M

theorem square_stability {β B s : ℝ} (hb : 0 < β) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    Thermodynamic (squareFamily (N := N) β B) β s := by
  obtain ⟨r,hr,h'⟩ := square_room hb hs h
  have hr₀ := hs.trans hr.le
  obtain ⟨R,hR,hv⟩ := eventually_square_volumes hb hB hr₀ h'
  refine assemble_pressure _ (B := (sitesPerCell 2:ℝ) * gamma (ratio N β B))
    (C := squarePressureCost N β B) (r := 0) rfl hb.le hs hr (tilt_range h.ratio.1 h.ratio.2).1 ?_
  filter_upwards [hv,square_series_eventually hb.le hB hr₀ h'] with L hl he
  intro _ J K hJK
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hJK
  refine ⟨volume_stability _ _ _ _ _ hr₀ ((hl J K h₁ h₂ h₃ h₄).shrink hR.le),?_⟩
  intro M _ hm
  rw [PressureFamily.finite,meshes_apply _ hm]
  exact he J K h₁ h₂ h₃ h₄ M

end
end PolymerGas.Pressure
