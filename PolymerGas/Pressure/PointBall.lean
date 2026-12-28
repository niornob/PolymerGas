import PolymerGas.Pressure.PointHolomorphic
import PolymerGas.Pressure.HybridRoom

/-! A common neighborhood of any admissible closed source ball for the electric endpoint. -/

namespace PolymerGas.Pressure
open Point Filter
open scoped Classical
noncomputable section

variable {N D : ℕ} [NeZero N]

theorem eventually_point_analytic {β A B U s : ℝ} (hb : 0 < β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, A ≤ K c) (_ : ∀ c, K c ≤ U),
    let V := Metric.ball (0 : Sources N (Link D L)) r
    let P := pointDensity (N := N) β J K M
    DifferentiableOn ℂ P V ∧ ∀ t ∈ V, ‖P t‖ ≤ pointPressureCost N D β A B U r := by
  obtain ⟨r,hr,h'⟩ := hybrid_room hb hs h
  have hr₀ := hs.trans hr.le
  refine ⟨r,hr,?_⟩
  filter_upwards [point_certified hb.le ha hB hr₀ h',eventually_point_pressure (U := U)
    hb.le ha hB hr₀ h',eventually_ge_atTop 16] with L hc hp hl
  intro _ M _ J K hj hjb hk hu
  have ht (t : Sources N (Link D L)) (ht : t ∈ Metric.ball 0 r) :=
    (norm_le_iff t hr₀).mp (le_of_lt (by simpa using ht : ‖t‖ < r))
  have hg := tilt_range h.ratio.1 h.ratio.2
  refine ⟨point_holomorphic β J K M
      (ε := pointError N D L (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*r)-1))
      hg.1 hg.2.1 h.dimension hl Metric.isOpen_ball hb.le hj ?_,?_⟩
  · intro t hmem
    exact hc M J K _ _ hj hjb hk (read_zero Sum.inl t) (read_zero Sum.inr t) (ht t hmem)
  · intro t hmem
    exact (hp M J K _ _ hj hjb hk hu (read_zero Sum.inl t) (read_zero Sum.inr t)
      (ht t hmem)).2.2.1

end
end PolymerGas.Pressure
