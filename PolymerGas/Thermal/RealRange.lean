import PolymerGas.Thermal.TorusTube

namespace PolymerGas.Thermal
noncomputable section

open Filter Topology

/-- The metric on cell bases has integral displacements. -/
theorem range_floor {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : n ≤ ⌊x⌋₊ ↔ (n : ℝ) ≤ x :=
  Nat.le_floor_iff hx

theorem range_sublinear (r : ℕ → ℝ) (h : ∀ L, 0 ≤ r L)
    (hr : Tendsto (fun L : ℕ => r L/L) atTop (𝓝 0)) :
    Tendsto (fun L : ℕ => (⌊r L⌋₊ : ℝ)/L) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun L => by positivity) ?_
  exact Eventually.of_forall fun L =>
    div_le_div_of_nonneg_right (Nat.floor_le (h L)) (by positivity)

end
end PolymerGas.Thermal
