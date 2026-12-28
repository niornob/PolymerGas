import PolymerGas.Percolation.MiddleSharp

/-! A uniform derivative bound forbids trapping a curve between two
interior probabilities on a fixed interval. -/
namespace PolymerGas.Gauge
open Filter Topology
open scoped Classical
noncomputable section

variable (N p : ℕ) [Fact N.Prime] (e : Bool)

theorem imageCurve_escape {a b ε : ℝ} (hab : a < b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, imageCurve N p e n a < ε ∨ 1 - ε < imageCurve N p e n b := by
  have hd := sub_pos.mpr hab
  filter_upwards [imageCurve_sharp N p e a b he (one_div_pos.mpr hd)] with n hn
  by_contra! h
  have hc : Continuous (imageCurve N p e n) :=
    continuous_iff_continuousAt.mpr fun x => (imageCurve_deriv N p e n x).continuousAt
  obtain ⟨u,hu,hdu⟩ := exists_hasDerivAt_eq_slope (imageCurve N p e n) _ hab hc.continuousOn
    (fun x _ => imageCurve_deriv N p e n x)
  have hm := imageCurve_mono N p e n
  have hh := hn u hu.1.le hu.2.le (h.1.trans (hm hu.1.le)) ((hm hu.2.le).trans h.2)
  rw [hdu, div_lt_div_iff_of_pos_right hd] at hh
  linarith [(imageCurve_range N p e n a).1, (imageCurve_range N p e n b).2]

theorem imageCurve_above {a b η : ℝ} (hab : a < b) (hp : 0 < η)
    (h : ∀ n, η ≤ imageCurve N p e n a) :
    Tendsto (fun n => imageCurve N p e n b) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [imageCurve_escape N p e hab (lt_min hp (sub_pos.mpr hc))] with n hn
    have ht := hn.resolve_left (not_lt.mpr ((min_le_left _ _).trans (h n)))
    linarith [min_le_right η (1-c)]
  · intro c hc
    exact Eventually.of_forall fun n => lt_of_le_of_lt (imageCurve_range N p e n b).2 hc

theorem imageCurve_below {a b η : ℝ} (hab : a < b) (hp : 0 < η)
    (h : ∀ n, imageCurve N p e n b ≤ 1 - η) :
    Tendsto (fun n => imageCurve N p e n a) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Eventually.of_forall fun n => lt_of_lt_of_le hc (imageCurve_range N p e n a).1
  · intro c hc
    filter_upwards [imageCurve_escape N p e hab (lt_min hp hc)] with n hn
    exact (hn.resolve_right (not_lt.mpr ((h n).trans (sub_le_sub_left (min_le_left η c) 1)))).trans_le
      (min_le_right _ _)

theorem middle_of_critical_full {η : ℝ} (hp : 0 < η)
    (h : ∀ n, η ≤ imageCurve N p true n (criticalOdds N)) : MiddleInput N p := by
  have hn := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : N.Prime).pos : 0 < (N:ℝ))
  let q := Real.sqrt N ^ (2*(p+2)).choose (p+2)
  have hq : 0 < q := pow_pos hn _
  constructor
  · intro _ t ht hlt
    have hu : logOdds (openProb t) < criticalOdds N :=
      (logOdds_lt (open_strict ht) (open_range t ht.le).2 hn).mpr hlt
    have hz (n) : imageCurve N p false n (criticalOdds N) ≤ 1 - η/q := by
      have he : imageCurve N p true n (criticalOdds N) =
          q * (1 - imageCurve N p false n (criticalOdds N)) := middle_critical N p n
      have ha := (h n).trans_eq he
      rw [le_sub_comm, div_le_iff₀ hq, mul_comm]
      exact ha
    simp_rw [← oddsLaw_eq_prcm _ _ ht]
    exact imageCurve_below N p false hu (div_pos hp hq) hz
  · intro _ t ht hgt
    have hu : criticalOdds N < logOdds (openProb t) :=
      (lt_logOdds (open_strict ht) (open_range t ht.le).2 hn).mpr hgt
    simp_rw [← oddsLaw_eq_prcm _ _ ht]
    exact imageCurve_above N p true hu hp h

end
end PolymerGas.Gauge
