import PolymerGas.Geometry.Spacetime

/-! The spacetime differential as signed incidence data. Index p corresponds to degree p+1. -/

namespace PolymerGas.Spacetime
open Matrix
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R) (M : ℕ)

def differential (p : ℤ) : Col X p M →ₗ[R] Col X (p+1) M where
  toFun := D X p M
  map_add' φ ψ := by
    funext u
    rcases u with ⟨i,c⟩ | ⟨i,b⟩
    · simp only [D_horizontal, Cellular.d_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · simp only [D_vertical, Cellular.d_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
  map_smul' a φ := by
    funext u
    rcases u with ⟨i,c⟩ | ⟨i,b⟩
    · simp only [D_horizontal, Cellular.d_apply, Pi.smul_apply, RingHom.id_apply,
        smul_eq_mul, mul_left_comm _ a, Finset.mul_sum]
    · simp only [D_vertical, Cellular.d_apply, Pi.smul_apply, RingHom.id_apply,
        smul_eq_mul, mul_left_comm _ a, Finset.mul_sum, mul_add]
      ring

variable [NeZero M]

def product : Cellular R where
  cell p := Cell X p M
  bd p := (LinearMap.toMatrix' (differential X M p))ᵀ
  square p := by
    have h : (differential X M (p+1)).comp (differential X M p) = 0 :=
      LinearMap.ext (D_sq X p M)
    rw [← transpose_mul, ← LinearMap.toMatrix'_comp, h, map_zero, transpose_zero]

theorem product_d (p : ℤ) (φ : Col X p M) : (product X M).d p φ = D X p M φ := by
  change ((LinearMap.toMatrix' (differential X M p))ᵀ)ᵀ *ᵥ φ = _
  rw [transpose_transpose, LinearMap.toMatrix'_mulVec]
  rfl

/-- Dual chains labelled by their paired primal cells, as in eq:Xi-fixed-charge. -/
def productDual : Dual (product X M) where
  cell p := Cell X p M
  θ _ := Equiv.refl _
  bd p := ((product X M).bd p)ᵀ
  incidence _ _ _ := rfl

theorem product_vartheta (p : ℤ) (x : Col X p M) :
    (productDual X M).vartheta p x = x := rfl

end
end PolymerGas.Spacetime
