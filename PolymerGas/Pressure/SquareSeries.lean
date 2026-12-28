import PolymerGas.Pressure.UniformLog
import PolymerGas.Pressure.SquareLimit

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster Point Cubical Quantum
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L]
variable (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ) (M : ℕ) [NeZero M]

def squareSeries : LogSeries (Sources N (Link 2 L)) where
  reference _ := squareReference β J K N
  connected x := logCoeff squareKernel (squareActivity β J K (shiftSource x) (clockSource x) M)
  mass x := tupleMass squareKernel (squareActivity β J K (shiftSource x) (clockSource x) M)
  dominates _ := tuple_dominates _ _
  correction _ := 0

theorem square_series {γ : ℝ} (hg : 0 < γ) {U : Set (Sources N (Link 2 L))}
    (hc : ∀ x ∈ U, SquareExpansion (squareActivity β J K (shiftSource x) (clockSource x) M) γ) :
    AbsoluteLog (squareSeries β J K M) U ((L:ℂ)^2) (squareDensity β J K M) γ
      ((sitesPerCell 2:ℝ) * γ * (L:ℝ)^2) := by
  rw [mul_right_comm _ γ]
  refine absolute_log (B := (sitesPerCell 2:ℝ) * (L:ℝ)^2 * γ) hg ?_ ?_ ?_
  · intro x hx n
    exact mass_bound squareKernel _ (labelCost γ) (label_cost_floor hg.le)
      (by positivity) (fun k => (hc x hx).2.2.2.2.2.2 (k*γ)) n
  · intro x _
    change ‖(0:ℂ)‖ ≤ 1/2
    norm_num
  · intro x _
    have hn : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
    rw [squareDensity,squarePressure,mul_div_cancel₀ _ (pow_ne_zero _ hn)]
    simp only [squareSeries,add_zero,Complex.log_one]
    rfl

omit [NeZero L] [NeZero M] in
theorem square_series_eventually {β B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : SquareRegion N squareDegree (ratio N β B) (Real.exp (β*s)-1)) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B)
    (M : ℕ) [NeZero M],
    AbsoluteLog (squareSeries (N := N) β J K M) (closedBall 0 s) ((L:ℂ)^2)
      (squareDensity β J K M) (gamma (ratio N β B))
      ((sitesPerCell 2:ℝ) * gamma (ratio N β B) * (L:ℝ)^2) := by
  filter_upwards [eventually_square_expansion hb hB h] with L hc
  intro _ J K hj hjb hk hkb M _
  refine square_series β J K M (tilt_range h.ratio.1 h.ratio.2).1 ?_
  intro x hx
  exact hc M J K _ _ hj hjb hk hkb (read_zero Sum.inl x) (read_zero Sum.inr x)
    ((norm_le_iff x hs).mp (by simpa using hx))

end
end PolymerGas.Pressure
