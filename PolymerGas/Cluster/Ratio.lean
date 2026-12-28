import PolymerGas.Cluster.Change

/-! A fixed family changes the small-polymer gas by bounded multipliers.
Control even the majorant obtained by expanding the exponential. -/

namespace PolymerGas.Cluster
noncomputable section

variable {P I : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)
  (w : P → ℂ) (b d : I → ℝ)

def absoluteRatio := Real.exp (∑' n, delta ζ z w n)

def dressed (i : I) := b i * Real.exp (d i)

theorem absoluteRatio_series :
    HasSum (fun j : ℕ => (∑' n, delta ζ z w n) ^ j / (j.factorial : ℝ))
      (absoluteRatio ζ z w) := by
  rw [absoluteRatio, Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

variable (hs : ∀ x y, ζ x y = ζ y x) (hb : ∀ x y, ‖1 + ζ x y‖ ≤ 1)
    (hk : KP ζ z a) (hw : ∀ x, ‖w x‖ ≤ 1)

include hs hb hk hw in
theorem ratio_exp :
    partition ζ (change z w) / partition ζ z =
      Complex.exp (clusterLog ζ (change z w) - clusterLog ζ z) := by
  rw [Complex.exp_sub, (kp_expansion _ _ _ hs hb hk).2.2.1,
    (kp_expansion _ _ _ hs hb (kp_change ζ z a w hk hw)).2.2.1]

include hs hb hk hw in
theorem ratio_absolute :
    ‖partition ζ (change z w) / partition ζ z‖ ≤ absoluteRatio ζ z w := by
  rw [ratio_exp ζ z a w hs hb hk hw, Complex.norm_exp, absoluteRatio]
  apply Real.exp_le_exp.mpr
  exact (Complex.re_le_norm _).trans (log_delta ζ z a w hs hb hk hw)

include hs hb hk hw in
theorem fixed_large_family (s : Finset I) (hn : ∀ i ∈ s, 0 ≤ b i)
    (hc : changeCost z a w ≤ ∑ i ∈ s, d i) :
    ‖partition ζ (change z w) / partition ζ z‖ * (∏ i ∈ s, b i) ≤
      absoluteRatio ζ z w * (∏ i ∈ s, b i) ∧
    absoluteRatio ζ z w * (∏ i ∈ s, b i) ≤ ∏ i ∈ s, dressed b d i := by
  have h := Finset.prod_nonneg hn
  refine ⟨mul_le_mul_of_nonneg_right (ratio_absolute ζ z a w hs hb hk hw) h,?_⟩
  unfold dressed
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((absolute_change ζ z a w hs hb hk hw).2.trans hc)) h

end
end PolymerGas.Cluster
