import PolymerGas.Pressure.FixedVolume
import PolymerGas.Pressure.PointBall

/-! The electric endpoint and the branch of its quantum pressure. -/

namespace PolymerGas.Pressure
open Filter Point Cubical
open scoped Classical
noncomputable section

variable {N D : ℕ} [NeZero N]

theorem eventually_point_volumes {β A B U s : ℝ} (hb : 0 < β) (ha : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, A ≤ K c) (_ : ∀ c, K c ≤ U),
    VolumeBounds ((L:ℝ)^D) (pointPressureCost N D β A B U r) r 1
      (trotterFamily (torus (ZMod N) D L) 0 β (fun a => J a) (fun c => K c))
      (meshes 1 (fun M _ _ => pointDensity β J K M)) := by
  obtain ⟨r,hr,h'⟩ := hybrid_room hb hs h
  have hr₀ := hs.trans hr.le
  obtain ⟨R,hR,he⟩ := eventually_point_analytic (U := U) hb ha hB hr₀ h'
  refine ⟨r,hr,?_⟩
  filter_upwards [he,eventually_point_pressure (U := U) hb.le ha hB hr₀ h'] with L hd hp
  intro _ J K hj hjb hk hu
  refine volume_bounds _ _ _ _ _ hr₀ hR _ (fun M _ _ => (hd M J K hj hjb hk hu).1) ?_ ?_
  · intro M _ _
    have hz := source_origin (N := N) (I := Link D L)
    rw [pointDensity,hz.1,hz.2]
    exact (hp M J K 0 0 hj hjb hk hu (by simp) (by simp) (by simpa using fun _ : Link D L => hr₀)).1
  · intro M _ _ t ht
    have hc := hp M J K _ _ hj hjb hk hu (read_zero Sum.inl t) (read_zero Sum.inr t) ht
    exact ⟨hc.2.1,hc.2.2.1⟩

theorem eventually_point_limit {β A B U s : ℝ} (hb : 0 < β) (ha : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, A ≤ K c) (_ : ∀ c, K c ≤ U),
    QuantumPressure ((L:ℝ)^D) (pointPressureCost N D β A B U r) r
      (quantumFamily (torus (ZMod N) D L) 0 β (fun a => J a) (fun c => K c))
      (meshes 1 (fun M _ _ => pointDensity β J K M)) := by
  obtain ⟨r,hr,hv⟩ := eventually_point_volumes (U := U) hb ha hB hs h
  refine ⟨r,hr,?_⟩
  filter_upwards [hv] with L hl
  intro _ J K hj hjb hk hu
  exact VolumeBounds.quantum _ _ _ _ _ (hs.trans hr.le) (hl J K hj hjb hk hu)

end
end PolymerGas.Pressure
