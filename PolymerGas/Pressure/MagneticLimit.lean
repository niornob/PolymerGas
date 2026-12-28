import PolymerGas.Pressure.FixedVolume
import PolymerGas.Pressure.MagneticBall

/-! The magnetic endpoint and the branch of its quantum pressure. -/

namespace PolymerGas.Pressure
open Filter Point Cubical
open scoped Classical
noncomputable section

variable {N D p : ℕ} [NeZero N]

theorem eventually_magnetic_volumes (hdim : p+1+(0+1) = D)
    {β A B U s : ℝ} (hb : 0 < β) (ha : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : (torus (ZMod N) D L).cell p → ℝ) (K : (torus (ZMod N) D L).cell (p+1+1) → ℝ)
    (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B) (_ : ∀ a, A ≤ J a) (_ : ∀ a, J a ≤ U),
    VolumeBounds ((L:ℝ)^D) (pointPressureCost N D β A B U r) r 1
      (trotterFamily (torus (ZMod N) D L) p β (fun a => J a) (fun c => K c))
      (meshes 1 (fun M _ _ => magneticDensity hdim β J K M)) := by
  obtain ⟨r,hr,h'⟩ := hybrid_room hb hs h
  have hr₀ := hs.trans hr.le
  obtain ⟨R,hR,he⟩ := eventually_magnetic_analytic hdim (U := U) hb ha hB hr₀ h'
  refine ⟨r,hr,?_⟩
  filter_upwards [he,eventually_magnetic_pressure hdim (U := U) hb.le ha hB hr₀ h'] with L hd hp
  intro _ J K hk hkb hj hu
  refine volume_bounds _ _ _ _ _ hr₀ hR _ (fun M _ _ => (hd M J K hk hkb hj hu).1) ?_ ?_
  · intro M _ _
    have hz := source_origin (N := N) (I := (torus (ZMod N) D L).cell (p+1))
    rw [magneticDensity,hz.1,hz.2]
    exact (hp M J K 0 0 hk hkb hj hu (by simp) (by simp)
      (by simpa using fun _ : (torus (ZMod N) D L).cell (p+1) => hr₀)).1
  · intro M _ _ t ht
    have hc := hp M J K _ _ hk hkb hj hu (read_zero Sum.inl t) (read_zero Sum.inr t) ht
    exact ⟨hc.2.1,hc.2.2.1⟩

theorem eventually_magnetic_limit (hdim : p+1+(0+1) = D)
    {β A B U s : ℝ} (hb : 0 < β) (ha : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : (torus (ZMod N) D L).cell p → ℝ) (K : (torus (ZMod N) D L).cell (p+1+1) → ℝ)
    (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B) (_ : ∀ a, A ≤ J a) (_ : ∀ a, J a ≤ U),
    QuantumPressure ((L:ℝ)^D) (pointPressureCost N D β A B U r) r
      (quantumFamily (torus (ZMod N) D L) p β (fun a => J a) (fun c => K c))
      (meshes 1 (fun M _ _ => magneticDensity hdim β J K M)) := by
  obtain ⟨r,hr,hv⟩ := eventually_magnetic_volumes hdim (U := U) hb ha hB hs h
  refine ⟨r,hr,?_⟩
  filter_upwards [hv] with L hl
  intro _ J K hk hkb hj hu
  exact VolumeBounds.quantum _ _ _ _ _ (hs.trans hr.le) (hl J K hk hkb hj hu)

end
end PolymerGas.Pressure
