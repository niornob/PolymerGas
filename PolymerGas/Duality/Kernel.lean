import PolymerGas.Gas.Affine

namespace PolymerGas.Duality

open Matrix ZMod AddChar
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {I C : Type} [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]
  (D : (I → ZMod N) →ₗ[ZMod N] (C → ZMod N))
  (B : (C → ZMod N) →ₗ[ZMod N] (I → ZMod N))

private theorem dot_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ZMod N) :
    (∑ y : ι → ZMod N, stdAddChar (a ⬝ᵥ y)) =
      if a = 0 then (N : ℂ) ^ Fintype.card ι else 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [if_neg ha]
    simp_rw [dotProduct_comm a]
    exact PolymerGas.Gas.full_sum_zero a ha

private theorem kernel_sum :
    (∑ x, ∑ y, stdAddChar (D x ⬝ᵥ y)) =
      (Nat.card (LinearMap.ker D) : ℂ) * (N : ℂ) ^ Fintype.card C := by
  simp_rw [dot_sum]
  rw [Gas.restrict_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card, LinearMap.mem_ker]

theorem kernel_balance (h : ∀ x y, D x ⬝ᵥ y = x ⬝ᵥ B y) :
    (Nat.card (LinearMap.ker D) : ℂ) * (N : ℂ) ^ Fintype.card C =
      (Nat.card (LinearMap.ker B) : ℂ) * (N : ℂ) ^ Fintype.card I := by
  rw [← kernel_sum D, ← kernel_sum B, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
    rw [h, dotProduct_comm]

end
end PolymerGas.Duality
