import PolymerGas.Pressure.FixedVolume
import PolymerGas.Pressure.SquareBall

/-! The two-dimensional square gas and the branch of its quantum pressure. -/

namespace PolymerGas.Pressure
open Filter Point Cubical
open scoped Classical
noncomputable section

variable {N D : ℕ} [NeZero N]

theorem eventually_square_volumes {β B s : ℝ} (hb : 0 < β) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B),
    VolumeBounds ((L:ℝ)^2) (squarePressureCost N β B) r 1
      (trotterFamily (torus (ZMod N) 2 L) 0 β (fun a => J a) (fun c => K c))
      (meshes 1 (fun M _ _ => squareDensity β J K M)) := by
  obtain ⟨r,hr,h'⟩ := square_room hb hs h
  have hr₀ := hs.trans hr.le
  obtain ⟨R,hR,ha⟩ := eventually_square_analytic hb hB hr₀ h'
  refine ⟨r,hr,?_⟩
  filter_upwards [ha,eventually_square_pressure hb.le hB h'] with L hd hp
  intro _ J K hj hjb hk hkb
  refine volume_bounds _ _ _ _ _ hr₀ hR _ (fun M _ _ => (hd M J K hj hjb hk hkb).1) ?_ ?_
  · intro M _ _
    have hz := source_origin (N := N) (I := Link 2 L)
    rw [squareDensity,hz.1,hz.2]
    exact square_pressure_real β J K M
  · intro M _ _ t ht
    have hc := hp M J K _ _ hj hjb hk hkb (read_zero Sum.inl t) (read_zero Sum.inr t) ht
    exact ⟨hc.2.1,hc.2.2.1⟩

theorem eventually_square_limit {β B s : ℝ} (hb : 0 < β) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B),
    QuantumPressure ((L:ℝ)^2) (squarePressureCost N β B) r
      (quantumFamily (torus (ZMod N) 2 L) 0 β (fun a => J a) (fun c => K c))
      (meshes 1 (fun M _ _ => squareDensity β J K M)) := by
  obtain ⟨r,hr,hv⟩ := eventually_square_volumes hb hB hs h
  refine ⟨r,hr,?_⟩
  filter_upwards [hv] with L hl
  intro _ J K hj hjb hk hkb
  exact VolumeBounds.quantum _ _ _ _ _ (hs.trans hr.le) (hl J K hj hjb hk hkb)

end
end PolymerGas.Pressure
