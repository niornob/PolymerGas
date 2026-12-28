import PolymerGas.Pressure.Sources

namespace PolymerGas.Pressure

open scoped Classical
noncomputable section

/-- Reindex a source field along a map of site types. -/
def pullSourcesLinearMap {N : ℕ} [NeZero N] {I J : Type} [Fintype I] [Fintype J]
    (f : J → I) : Sources N I →ₗ[ℂ] Sources N J where
  toFun x j := x (f j)
  map_add' x y := by
    funext j
    rfl
  map_smul' c x := by
    funext j
    rfl

theorem pullSourcesLinearMap_norm_le {N : ℕ} [NeZero N] {I J : Type} [Fintype I] [Fintype J]
    (f : J → I) (x : Sources N I) : ‖pullSourcesLinearMap f x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  have hx : ∀ i, ‖x i‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mp le_rfl
  exact hx (f j)

/-- Pull a source field back along a map of site types. -/
def pullSources {N : ℕ} [NeZero N] {I J : Type} [Fintype I] [Fintype J]
    (f : J → I) : Sources N I →L[ℂ] Sources N J :=
  (pullSourcesLinearMap f).mkContinuous 1 (by
    intro x
    simpa using pullSourcesLinearMap_norm_le f x)

theorem pull_norm {N : ℕ} [NeZero N] {I J : Type} [Fintype I] [Fintype J]
    (f : J → I) (x : Sources N I) : ‖pullSources f x‖ ≤ ‖x‖ := by
  simpa [pullSources] using pullSourcesLinearMap_norm_le f x

end
end PolymerGas.Pressure
