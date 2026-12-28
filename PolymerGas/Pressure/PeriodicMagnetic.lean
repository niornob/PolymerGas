import PolymerGas.Pressure.RepeatPressure
import PolymerGas.Pressure.MagneticLimit

namespace PolymerGas.Pressure
open Filter Point Cubical
open scoped Classical
noncomputable section

variable {N D p : ℕ} [NeZero N]

theorem periodic_magnetic (hdim : p+1+(0+1) = D)
    {β A B U s : ℝ} (hb : 0 < β) (ha : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1))
    {q : ℕ} [NeZero q]
    (J : (torus (ZMod N) D q).cell p → ℝ) (K : (torus (ZMod N) D q).cell (p+1+1) → ℝ)
    (hk : ∀ c, 0 ≤ K c) (hkb : ∀ c, K c ≤ B) (hj : ∀ a, A ≤ J a) (hu : ∀ a, J a ≤ U) :
    ∃ r : ℝ, s < r ∧ PeriodicConvergence (N := N) (d := D) (p := p) q 1 r
      (fun _ _ => meshes 1 (fun M _ _ => magneticDensity hdim β
        (fun a => J (periodCell q a)) (fun c => K (periodCell q c)) M)) := by
  obtain ⟨r,hr,hv⟩ := eventually_magnetic_volumes hdim (U := U) hb ha hB hs h
  refine ⟨r,hr,periodic_of_volumes (p := p) (d := D) J K (C := (pointPressureCost N D β A B U r))
    hdim hb.le (hs.trans hr.le) _ ?_⟩
  filter_upwards [hv] with L hl
  intro _
  exact hl _ _ (fun _ => hk _) (fun _ => hkb _) (fun _ => hj _) (fun _ => hu _)

end
end PolymerGas.Pressure
