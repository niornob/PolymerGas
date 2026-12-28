import PolymerGas.Point.SquareStatic
import PolymerGas.Point.SquareSeries

/-! The inactive part of the rooted estimate is unconditional. The active part uses a separate counting hypothesis. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L]
    (β : ℝ) (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (g f : Link 2 L → ZMod N → ℂ) (M : ℕ) [NeZero M]
variable {r : TorusSite 2 L}

def squareRootWeight (γ : ℝ) (z : Profile N 2 L) :=
  ‖squareWeight β J K g f M z‖ * Real.exp (2 * squareCost γ (centers z) z.links.card)

theorem square_static_sum (S : Finset (Profile N 2 L))
    (hS : ∀ z ∈ S, SquareRoot r z) (he : ∀ z ∈ S, z.links = ∅)
    (γ : ℝ) {B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, 0 ≤ K c) (hkb : ∀ c, K c ≤ B)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s) :
    (∑ z ∈ S, squareRootWeight β J K g f M γ z) ≤ uniformSum N 2 L (ratio N β B) γ := by
  let c := (ratio N β B * Real.exp (2*γ))^(L^2)
  have hc : 0 ≤ c := pow_nonneg (mul_nonneg (ratio_range hb hB).1 (Real.exp_pos _).le) _
  refine (Finset.sum_le_sum (g := fun _ => c) ?_).trans ?_
  · intro z hz
    unfold squareRootWeight
    refine (mul_le_mul_of_nonneg_right
      (square_activity β J K g f M z hb hB hj hjb hk hkb hg hf hs)
      (Real.exp_pos _).le).trans_eq ?_
    rw [static_centers (hS z hz) (he z hz),he z hz,Finset.card_empty,pow_zero,mul_one,
      squareCost,Nat.cast_zero,add_zero]
    unfold c
    rw [mul_pow,← Real.exp_nat_mul]
    congr 2
    ring
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (static_square_card S hS he)) hc

def SquareCountBound (N Δ L : ℕ) [NeZero L] :=
  ∀ r : TorusSite 2 L, ∀ v k : ℕ, 1 ≤ k → ∀ S : Finset (Profile N 2 L),
    (∀ z ∈ S, SquareRoot r z) → (∀ z ∈ S, centers z = v) → (∀ z ∈ S, z.links.card = k) →
    S.card ≤ squareCount N Δ v k

theorem square_active_sum {Δ : ℕ} (hc : SquareCountBound N Δ L)
    (S : Finset (Profile N 2 L)) (hS : ∀ z ∈ S, SquareRoot r z)
    (he : ∀ z ∈ S, 1 ≤ z.links.card) {B s : ℝ} (hb : 0 ≤ β) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, 0 ≤ K c) (hkb : ∀ c, K c ≤ B)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    (h : SquareRegion N Δ (ratio N β B) (Real.exp (β*s)-1)) :
    (∑ z ∈ S, squareRootWeight β J K g f M (gamma (ratio N β B)) z) ≤
      squareSum N Δ (ratio N β B) (Real.exp (β*s)-1) := by
  refine square_series S _ centers (fun z => z.links.card) h he ?_ ?_
  · intro v k T hT hv hk
    rcases T.eq_empty_or_nonempty with ht | ⟨z,hz⟩
    · simp [ht]
    · exact hc r v k ((he z (hT hz)).trans_eq (hk z hz)) T
        (fun i hi => hS i (hT hi)) hv hk
  · intro z _
    exact mul_le_mul_of_nonneg_right
      (square_activity β J K g f M z hb hB hj hjb hk hkb hg hf hs) (Real.exp_pos _).le

end
end PolymerGas.Point
