import PolymerGas.Pressure.RepeatPressure
import PolymerGas.Pressure.PointLimit

namespace PolymerGas.Pressure
open Filter Point Cubical
open scoped Classical
noncomputable section

variable {N D : ℕ} [NeZero N]

theorem periodic_point {β A B U s : ℝ} (hb : 0 < β) (ha : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1))
    {q : ℕ} [NeZero q]
    (J : Vtx D q → ℝ) (K : Tile D q → ℝ)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c) (hu : ∀ c, K c ≤ U) :
    ∃ r : ℝ, s < r ∧ PeriodicConvergence (N := N) (d := D) (p := 0) q 1 r
      (fun _ _ => meshes 1 (fun M _ _ => pointDensity β
        (fun a => J (periodCell q a)) (fun c => K (periodCell q c)) M)) := by
  obtain ⟨r,hr,hv⟩ := eventually_point_volumes (U := U) hb ha hB hs h
  refine ⟨r,hr,periodic_of_volumes (p := 0) (d := D) J K (C := (pointPressureCost N D β A B U r))
    (r := D-2) (by have := h.dimension; omega) hb.le (hs.trans hr.le) _ ?_⟩
  filter_upwards [hv] with L hl
  intro _
  exact hl _ _ (fun _ => hj _) (fun _ => hjb _) (fun _ => hk _) (fun _ => hu _)

end
end PolymerGas.Pressure
