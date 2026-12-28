import PolymerGas.Point.Products
import PolymerGas.Gas.Affine

/-! Summing the initial link configuration enforces the clock constraint independently on each link. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N))

def stateCount := (N:ℂ) ^ Fintype.card (X.cell ((0:ℤ)+1))

theorem state_count_ne : stateCount X ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))

theorem state_average (w : X.Col ((0:ℤ)+1)) :
    (∑ z, stdAddChar (z ⬝ᵥ w)) = if w = 0 then stateCount X else 0 := by
  split
  · next he =>
      subst w
      simp only [dotProduct_zero, AddChar.map_zero_eq_one,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,mul_one,stateCount]
      change (Fintype.card (X.cell ((0:ℤ)+1) → ZMod N) : ℂ) = _
      rw [Fintype.card_fun,ZMod.card,Nat.cast_pow]
  · next he => exact Gas.full_sum_zero w he

theorem state_constraint (m : X.Col ((0:ℤ)+1+1)) (ν : X.Col ((0:ℤ)+1)) :
    (∑ z : X.Col ((0:ℤ)+1), stdAddChar (-(X.d (0+1) z ⬝ᵥ m)) * stdAddChar (z ⬝ᵥ ν)) =
      if ν = X.boundary (0+1) m then stateCount X else 0 := by
  have he (z : X.Col ((0:ℤ)+1)) :
      -(X.d (0+1) z ⬝ᵥ m) + z ⬝ᵥ ν = z ⬝ᵥ (ν - X.boundary (0+1) m) := by
    rw [Cellular.stokes,dotProduct_sub,sub_eq_neg_add]
  simp_rw [← AddChar.map_add_eq_mul,he]
  simp only [state_average,sub_eq_zero]

end
end PolymerGas.Point
