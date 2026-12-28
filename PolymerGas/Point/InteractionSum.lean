import PolymerGas.Point.LocatedMass

/-! The contact and linking estimate for an arbitrary collection of filled components and any occupied test component. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {a x : TorusField N D L}

theorem interaction_sum {w : TorusField N D L → ℝ} {S₁ S₂ S₃ : ℝ}
    (h : MovingRoots (fun x => w x * locationFactor D (extent x)) S₁ S₂ S₃)
    (ha : ∃ r, AtRoot r a) (S : Finset (TorusField N D L)) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hr : ∀ x ∈ S, ∃ r, AtRoot r x) (d : TorusField N D L → ℂ)
    (hd : ∀ x ∈ S, ∃ F : Fillings x, d x = interaction a F) :
    (∑ x ∈ S, ‖d x - 1‖ * w x) ≤ interactionCost (spatialDegree D) D * influence a S₁ S₂ S₃ := by
  let T := S.filter fun x => d x ≠ 1
  have ht : T ⊆ S := Finset.filter_subset _ _
  have he : (∑ x ∈ T, ‖d x - 1‖ * w x) = ∑ x ∈ S, ‖d x - 1‖ * w x := by
    refine Finset.sum_subset ht ?_
    intro x hx hn
    have hh : d x = 1 := Classical.byContradiction fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩)
    simp [hh]
  rw [← he]
  have hl (x) (hx : x ∈ T) : Located a x := by
    obtain ⟨F,hF⟩ := hd x (ht hx)
    exact interaction_location F ha.choose_spec.legal (hr x (ht hx)).choose_spec.legal
      (hF ▸ (Finset.mem_filter.mp hx).2)
  have hm := located_mass h ha T (fun x hx => hw x (ht hx)) (fun x hx => hr x (ht hx)) hl
  have hn : 0 ≤ ∑ x ∈ T, w x := Finset.sum_nonneg fun x hx => hw x (ht hx)
  calc
    _ ≤ ∑ x ∈ T, 2 * w x := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨F,hF⟩ := hd x (ht hx)
      rw [hF]
      exact mul_le_mul_of_nonneg_right (interaction_diff F) (hw x (ht hx))
    _ ≤ 4 * (1+(spatialDegree D:ℝ)) * (rootCapacity D * influence a S₁ S₂ S₃) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) (spatialDegree D)]) hm hn (by positivity)
    _ = _ := by unfold interactionCost rootCapacity; ring

end
end PolymerGas.Point
