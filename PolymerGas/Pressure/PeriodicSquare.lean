import PolymerGas.Pressure.RepeatPressure
import PolymerGas.Pressure.SquareLimit

namespace PolymerGas.Pressure
open Filter Point Cubical
open scoped Classical
noncomputable section

variable {N D : ℕ} [NeZero N]

theorem periodic_square {β B s : ℝ} (hb : 0 < β) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1))
    {q : ℕ} [NeZero q]
    (J : Vtx 2 q → ℝ) (K : Tile 2 q → ℝ)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, 0 ≤ K c) (hkb : ∀ c, K c ≤ B) :
    ∃ r : ℝ, s < r ∧ PeriodicConvergence (N := N) (d := 2) (p := 0) q 1 r
      (fun _ _ => meshes 1 (fun M _ _ => squareDensity β
        (fun a => J (periodCell q a)) (fun c => K (periodCell q c)) M)) := by
  obtain ⟨r,hr,hv⟩ := eventually_square_volumes hb hB hs h
  refine ⟨r,hr,periodic_of_volumes (p := 0) (d := 2) J K (C := (squarePressureCost N β B))
    (r := 0) rfl hb.le (hs.trans hr.le) _ ?_⟩
  filter_upwards [hv] with L hl
  intro _
  exact hl _ _ (fun _ => hj _) (fun _ => hjb _) (fun _ => hk _) (fun _ => hkb _)

end
end PolymerGas.Pressure
