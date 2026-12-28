import PolymerGas.Pressure.UniformLog
import PolymerGas.Pressure.PointMass

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster Point Cubical Quantum
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx D L → ℝ) (K : Tile D L → ℝ) (M : ℕ) [NeZero M]

def pointSeries : LogSeries (Sources N (Link D L)) where
  reference _ := referenceLog β J K N
  connected x := logCoeff pointKernel (smallWeight β J K (shiftSource x) (clockSource x) M)
  mass x := tupleMass pointKernel (smallWeight β J K (shiftSource x) (clockSource x) M)
  dominates _ := tuple_dominates _ _
  correction x := pointRemainder β J K (shiftSource x) (clockSource x) M

theorem point_series {γ ε C : ℝ} (hg : 0 < γ) (hu : γ ≤ 1) (hd : 3 ≤ D)
    {U : Set (Sources N (Link D L))}
    (hc : ∀ x ∈ U, Certified β J K (shiftSource x) (clockSource x) M γ ε)
    (hm : ∀ x ∈ U, (∑ i, ‖smallWeight β J K (shiftSource x) (clockSource x) M i‖ *
      Real.exp (2 * smallCost γ i)) ≤ C) :
    AbsoluteLog (pointSeries β J K M) U ((L:ℂ)^D) (pointDensity β J K M) γ C := by
  refine absolute_log hg ?_ ?_ ?_
  · intro x hx n
    have hl := (hc x hx).1
    have hmass := hm x hx
    refine mass_bound pointKernel _ (smallCost γ) (point_cost_floor hg.le hu)
      ((Finset.sum_nonneg fun _ _ => by positivity).trans hmass) ?_ n
    intro b
    have ht := (small_expansion β J K _ _ M hd hl (hc x hx).2.2.1).2.2.2.2 (b*γ)
    exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le)⟩
  · intro x hx
    have ht := (hc x hx).2.2.2
    exact ht.2.1.trans (ht.2.2.1.trans (hc x hx).2.1)
  · intro x _
    have hn : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
    rw [pointDensity,pointPressure,mul_div_cancel₀ _ (pow_ne_zero _ hn)]
    rfl

omit [NeZero L] [NeZero M] in
theorem point_series_eventually {β A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hs : 0 ≤ s)
    (h : Hybrid N (spatialDegree D) D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (J : Vtx D L → ℝ) (K : Tile D L → ℝ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, A ≤ K c) (M : ℕ) [NeZero M],
    AbsoluteLog (pointSeries (N := N) β J K M) (closedBall 0 s) ((L:ℂ)^D)
      (pointDensity β J K M) (gamma (ratio N β B)) (smallCostPerCell N D β A B s * (L:ℝ)^D) := by
  have hv := (uniform_decay N (show 0 < D from lt_of_lt_of_le (by decide : 0 < 3) h.dimension)
    h.ratio.1 h.ratio.2).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [point_certified hb ha hB hs h,hv] with L hc hv
  intro _ J K hj hjb hk M _
  have hg := tilt_range h.ratio.1 h.ratio.2
  apply point_series β J K M hg.1 hg.2.1 h.dimension
    (ε := pointError N D L (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1))
  · intro x hx
    exact hc M J K _ _ hj hjb hk (read_zero Sum.inl x) (read_zero Sum.inr x)
      ((norm_le_iff x hs).mp (by simpa using hx))
  · intro x hx
    have hu := (norm_le_iff x hs).mp (by simpa using hx)
    have ht := hc M J K _ _ hj hjb hk (read_zero Sum.inl x) (read_zero Sum.inr x) hu
    exact point_volume_mass β J K _ _ M hb ha hB hj hjb hk
      (read_zero Sum.inl x) (read_zero Sum.inr x) hu hs h hv.le ht.1

end
end PolymerGas.Pressure
