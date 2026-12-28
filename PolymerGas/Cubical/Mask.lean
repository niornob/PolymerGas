import PolymerGas.Geometry.Dual

namespace PolymerGas.Cubical

open Matrix
open scoped Classical

noncomputable section

def mask (R : Type) [CommRing R] {I : Type} (P : I → Prop) :
    (I → R) →ₗ[R] (I → R) :=
  { toFun := fun f i => if P i then f i else 0
    map_add' := by
      intro f g
      funext i
      by_cases h : P i <;> simp [h]
    map_smul' := by
      intro a f
      funext i
      by_cases h : P i <;> simp [h] }

theorem mask_apply {I R : Type} [CommRing R] (P : I → Prop)
    (f : I → R) (i : I) : mask R P f i = if P i then f i else 0 := rfl

theorem mask_zero {I R : Type} [CommRing R] (P : I → Prop) (f : I → R) :
    mask R P f = 0 ↔ ∀ i, P i → f i = 0 := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [mask_apply, hi] using this
  · intro h
    funext i
    by_cases hi : P i
    · simp [mask_apply, h i hi]
    · simp [mask_apply, hi]

theorem mask_dot {I R : Type} [CommRing R] [Fintype I] (P : I → Prop)
    (x y : I → R) : mask R P x ⬝ᵥ y = x ⬝ᵥ mask R P y := by
  simp only [dotProduct, mask_apply]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : P i <;> simp [h, mul_comm]

end
end PolymerGas.Cubical
