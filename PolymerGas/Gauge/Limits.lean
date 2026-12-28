import PolymerGas.Gauge.SpatialTwist
import PolymerGas.Gauge.Coset

/-! Free energy and the two one-sided squeezes away from criticality. -/
namespace PolymerGas.Gauge
open Filter Topology
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p M : ℕ) [NeZero M]
    (J : X.cell p → ℝ) (β k : ℝ) (ξ : X.Col (p+1+1))

def cost := -Real.log (ratio (β*k) X p ξ) / β

theorem exp_cost (hβ : 0 < β) :
    Real.exp (-β * cost X p β k ξ) = ratio (β*k) X p ξ := by
  rw [cost, neg_mul, mul_div_cancel₀ _ hβ.ne', neg_neg, Real.exp_log (ratio_pos _ _ _ _)]

theorem spatial_twist (hβ : 0 < β) :
    (Real.exp (-β * cost X p β k ξ) : ℂ) =
      twistTrace X p M J β k ξ / twistTrace X p M J β k 0 ∧
    Real.exp (-β * cost X p β k ξ) = classSum (β*k) X p ξ / classSum (β*k) X p 0 := by
  rw [trace_ratio, exp_cost X p β k ξ hβ]
  exact ⟨rfl,class_ratio _ _ _ _⟩

theorem squeeze_zero {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1))
    (h : ∀ n, 0 ≤ r n ∧ r n ≤ 1 - a n) : Tendsto r atTop (𝓝 0) := by
  have hu : Tendsto (fun n => 1 - a n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => (h n).1) (fun n => (h n).2)

theorem log_below {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ n, 1 - a n ≤ r n ∧ r n ≤ 1) :
    Tendsto (fun n => -Real.log (r n) / β) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => 1 - a n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha
  have hr : Tendsto r atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => (h n).1) (fun n => (h n).2)
  simpa using ((hr.log one_ne_zero).neg.div_const β)

theorem log_above (hβ : 0 < β) {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1))
    (h : ∀ n, 0 < r n ∧ r n ≤ 1 - a n) :
    Tendsto (fun n => -Real.log (r n) / β) atTop atTop := by
  have hr : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero ha (fun n => ⟨(h n).1.le,(h n).2⟩), Eventually.of_forall (fun n => (h n).1)⟩
  exact (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hr)).atTop_div_const hβ

end
end PolymerGas.Gauge
