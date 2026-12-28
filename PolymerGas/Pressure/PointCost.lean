import PolymerGas.Point.SmallLabels

namespace PolymerGas.Pressure
open PolymerGas.Point

noncomputable section

theorem point_cost_floor {N D L : ℕ} [NeZero L] {γ : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 1) (x : SmallLabel N D L) :
    γ ≤ smallCost γ x := by
  obtain ⟨r, hr⟩ := x.property.1
  have hcase : 0 < vertexCount x.val ∨ 0 < linkCount x.val ∨ 0 < tileCount x.val := by
    by_cases hv : vertexCount x.val = 0
    · by_cases he : linkCount x.val = 0
      · right
        right
        exact Nat.zero_lt_of_lt (tile_positive hr he hv)
      · right
        left
        exact Nat.pos_of_ne_zero he
    · left
      exact Nat.pos_of_ne_zero hv
  have hprod : 0 ≤ γ * (vertexCount x.val : ℝ) :=
    mul_nonneg hg (Nat.cast_nonneg _)
  unfold smallCost fieldCost rootCost
  rcases hcase with hv | he | ht
  · have hn : (1:ℝ) ≤ vertexCount x.val := by exact_mod_cast hv
    have hmul : γ ≤ γ * (vertexCount x.val : ℝ) := by nlinarith
    have hk : (0:ℝ) ≤ linkCount x.val := Nat.cast_nonneg _
    have ht' : (0:ℝ) ≤ tileCount x.val := Nat.cast_nonneg _
    linarith
  · have hk : (1:ℝ) ≤ linkCount x.val := by exact_mod_cast he
    have ht' : (0:ℝ) ≤ tileCount x.val := Nat.cast_nonneg _
    linarith
  · have hn : (1:ℝ) ≤ tileCount x.val := by exact_mod_cast ht
    have hk : (0:ℝ) ≤ linkCount x.val := Nat.cast_nonneg _
    linarith

end
end PolymerGas.Pressure
