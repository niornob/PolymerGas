import PolymerGas.Pressure.RepeatPressure
import PolymerGas.Pressure.ExtendedLimit

namespace PolymerGas.Pressure
open Activity Gas Quantum Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N m D k : ℕ} [NeZero m] [NeZero N] {ε A B β s : ℝ}

theorem periodic_extended (hs : Extended N D (k+2) ε A β s)
    (hm : m = ⌊β / duration ε A⌋₊) (hB : A ≤ B)
    {q : ℕ} [NeZero q]
    (J : (torus (ZMod N) D q).cell ((k:ℤ)+1) → ℝ) (K : (torus (ZMod N) D q).cell ((k:ℤ)+1+1+1) → ℝ)
    (hj : ∀ a, A ≤ J a ∧ J a ≤ B) (hk : ∀ c, A ≤ K c ∧ K c ≤ B) :
    ∃ r : ℝ, s < r ∧ PeriodicConvergence (N := N) (d := D) (p := (k+1)) q m r
      (fun _ _ => meshes m (fun M _ hM => extendedDensity (N := N) (k := k)
        (fun a => J (periodCell q a)) (fun c => K (periodCell q c))
        (TimeBlocks.balanced M m hM) β)) := by
  obtain ⟨r,hr,hv⟩ := eventually_extended_volumes hs hm hB
  refine ⟨r,hr,periodic_of_volumes (p := (k+1)) (d := D) J K (C := (pressureCost N D k m β B r))
    (r := D-(k+1)-2) (by have := hs.range; omega) (hs.duration_pos.le.trans hs.cold) (hs.source.trans hr.le) _ ?_⟩
  filter_upwards [hv] with L hl
  intro _
  exact hl _ _ (fun _ => hj _) (fun _ => hk _)

end
end PolymerGas.Pressure
