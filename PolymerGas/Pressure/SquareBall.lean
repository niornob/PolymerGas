import PolymerGas.Pressure.SquareHolomorphic

/-! Any closed source ball strictly inside the square threshold has a larger open ball with a uniform finite pressure bound. -/

namespace PolymerGas.Pressure
open Point Filter
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem square_room {β B s : ℝ} (hb : 0 < β) (hs : 0 ≤ s)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    ∃ r : ℝ, s < r ∧ SquareRegion N squareDegree (ratio N β B) (Real.exp (β*r)-1) := by
  let c := 1 + squareLimit N squareDegree (ratio N β B)
  have hc : Real.exp (β*s) < c := by unfold c; linarith [h.source.2]
  have hp := (Real.exp_pos _).trans hc
  have he : s < Real.log c / β := by
    rw [lt_div_iff₀ hb,mul_comm]
    exact (Real.lt_log_iff_exp_lt hp).mpr hc
  obtain ⟨r,hr,hr'⟩ := exists_between he
  refine ⟨r,hr,h.degree,h.ratio,sub_nonneg.mpr (Real.one_le_exp
    (mul_nonneg hb.le (hs.trans hr.le))),?_⟩
  rw [lt_div_iff₀ hb,mul_comm] at hr'
  have hu := (Real.lt_log_iff_exp_lt hp).mp hr'
  unfold c at hu
  linarith

theorem eventually_square_analytic {β B s : ℝ} (hb : 0 < β) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    ∃ r : ℝ, s < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (M : ℕ) [NeZero M]
    (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B),
    let U := Metric.ball (0 : Sources N (Link 2 L)) r
    let P := squareDensity (N := N) β J K M
    DifferentiableOn ℂ P U ∧ ∀ t ∈ U, ‖P t‖ ≤ squarePressureCost N β B := by
  obtain ⟨r,hr,h'⟩ := square_room hb hs h
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_square_expansion hb.le hB h',eventually_square_pressure hb.le hB h']
    with L he hp
  intro _ M _ J K hj hjb hk hkb
  have ht (t : Sources N (Link 2 L)) (ht : t ∈ Metric.ball 0 r) :=
    (norm_le_iff t (hs.trans hr.le)).mp (le_of_lt (by simpa using ht : ‖t‖ < r))
  refine ⟨square_holomorphic β J K M (tilt_range h'.ratio.1 h'.ratio.2).1
    Metric.isOpen_ball hb.le hj hk ?_,?_⟩
  · intro t hmem
    exact he M J K _ _ hj hjb hk hkb (read_zero Sum.inl t) (read_zero Sum.inr t) (ht t hmem)
  · intro t hmem
    exact (hp M J K _ _ hj hjb hk hkb (read_zero Sum.inl t) (read_zero Sum.inr t)
      (ht t hmem)).2.2.1

end
end PolymerGas.Pressure
