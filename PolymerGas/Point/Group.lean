import PolymerGas.Point.Fiber

/-! Sum the remaining character over the syndrome fibers with any syndrome-dependent weight. -/

namespace PolymerGas.Point
open ZMod Gas Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℤ)
    (ξ ν : X.Col (p+1)) (l : X.Col p) (w : X.Col (p+1+1) → ℂ)

theorem syndrome_sum :
    (Nat.card (LinearMap.ker (X.d (p+1))) : ℂ) *
      (∑ σ, w σ * fiberTrace X p σ ξ ν l) =
    if ξ - X.d p l = 0 then ∑ z, w (X.d (p+1) z) * stdAddChar (z ⬝ᵥ ν) else 0 := by
  have hn : (Nat.card (LinearMap.ker (X.d (p+1))) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  by_cases he : ξ - X.d p l = 0
  · rw [if_pos he,Finset.mul_sum]
    simp only [fiber_sum,if_pos he, mul_left_comm (Nat.card (LinearMap.ker (X.d (p+1))) : ℂ)
      (w _) _,mul_div_cancel₀ _ hn,Xi_fiber,sub_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp
  · simp [fiber_sum,he]

theorem fiber_empty (σ : X.Col (p+1+1)) (hσ : σ ∉ LinearMap.range (X.d (p+1))) :
    fiberTrace X p σ ξ ν l = 0 := by
  rw [fiber_sum]
  split
  · rw [Xi_empty _ _ _ _ _ (by rw [sub_zero]; exact hσ),zero_div]
  · rfl

end
end PolymerGas.Point
