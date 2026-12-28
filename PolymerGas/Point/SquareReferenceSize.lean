import PolymerGas.Point.ReferenceSize
import PolymerGas.Point.SquareReference

/-! The square reference contribution per unit area is bounded by twice log N plus twice the coupling scale. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {L : ℕ} [NeZero L] (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)

theorem square_reference_size (N : ℕ) [NeZero N] {B : ℝ} (hb : 0 ≤ β)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, 0 ≤ K c) (hkb : ∀ c, K c ≤ B) :
    ‖(squareReference β J K N : ℂ)‖ ≤ referenceCost N 2 β B B * (L:ℝ)^2 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hp : 0 ≤ squareReference β J K N :=
    add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hn))
      (Finset.sum_nonneg fun a _ => (star_log_bounds β N hb (hj a)).1))
      (Finset.sum_nonneg fun c _ => (star_log_bounds β N hb (hk c)).1)
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    (star_log_bounds β N hb (hj a)).2.trans (mul_le_mul_of_nonneg_left (hjb a) hb))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
    (star_log_bounds β N hb (hk c)).2.trans (mul_le_mul_of_nonneg_left (hkb c) hb))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,squareReference]
  refine (add_le_add (add_le_add le_rfl hv) ht).trans_eq ?_
  have h₂ : Fintype.card (Tile 2 L) = L^2 * Nat.choose 2 2 := card_cell 2 L 2
  have h₁ : Fintype.card (Link 2 L) = L^2 * Nat.choose 2 1 := card_cell 2 L 1
  have h₀ : Fintype.card (Vtx 2 L) = L^2 * Nat.choose 2 0 := card_cell 2 L 0
  rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,nsmul_eq_mul,
    nsmul_eq_mul,h₂,h₁,h₀,Nat.choose_zero_right,Nat.choose_one_right,referenceCost]
  push_cast
  ring

end
end PolymerGas.Point
