import PolymerGas.Point.Aggregate
import PolymerGas.Point.Independent

/-! At fixed vertex labels, active edges and face labels, the absolute sum costs no volume factor. -/

namespace PolymerGas.Point
open Quantum ZMod AddChar
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1)))
    (σ : X.Col ((0:ℤ)+1+1))

omit [NeZero N] in
theorem star_term_nonneg (n : X.cell 0 → ZMod M → ZMod N) : 0 ≤ starTerm X β J l n := by
  unfold starTerm
  split <;> positivity

theorem edge_term_nonneg (z : X.cell ((0:ℤ)+1) → EdgeHistory N M) :
    0 ≤ edgeTerm X β g f E z := by
  unfold edgeTerm
  split <;> positivity

theorem fixed_bound (u : ZMod M → Layer X) {A : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A)
    (hk : ∀ c, A ≤ K c) {C : ℕ}
    (hc : ∀ b, (Finset.univ.filter fun c => X.bd ((0:ℤ)+1) b c ≠ 0).card ≤ C) :
    ‖fixedWeight X β J K g f l E σ u‖ ≤
      starTerm X β J l (starAt X u) * edgeTerm X β g f E (edgeAt X u) *
        Real.exp (-β*A) ^ ((occupied σ).card - C * E.card) := by
  unfold fixedWeight
  split
  · next h =>
    obtain ⟨rfl,rfl⟩ := h
    have h₁ : ∀ a, ∑ i, starAt X u a i = charge X u a := fun a => (charge_at X u a).symm
    have h₂ : ∀ b, edgeAt X u b ≠ emptyHistory (Slots M) N ↔ b ∈ active X u :=
      fun b => (mem_active X u b).symm
    rw [starTerm,if_pos h₁,edgeTerm,if_pos h₂,spatialWeight,norm_mul,ordering_norm,mul_one,
      norm_mul,norm_mul,norm_prod,norm_prod,norm_prod,mul_comm _ (Real.exp _ ^ _)]
    unfold starAt
    rw [mul_comm (∏ a, ‖vertexWeight _ _ _‖), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (face_budget X u σ K hb ha hk hc) (by positivity)) (by positivity)
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg (star_term_nonneg X β J l _) (edge_term_nonneg X β g f E _))
      (by positivity)

theorem support_bound (M : ℕ) [NeZero M] {A B s : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (hB : 0 ≤ B)
    (hj : ∀ a, 0 ≤ J a) (hjb : ∀ a, J a ≤ B) (hk : ∀ c, A ≤ K c)
    (hg : ∀ b, g b 0 = 0) (hf : ∀ b, f b 0 = 0)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖g b j‖ + ‖f b j‖) ≤ s)
    {C : ℕ} (hc : ∀ b, (Finset.univ.filter fun c => X.bd ((0:ℤ)+1) b c ≠ 0).card ≤ C) :
    (∑ p, ‖grouped X β J K g f l E σ M p‖) ≤
      ratio N β B ^ (occupied l).card * (Real.exp (β*s) - 1) ^ E.card *
        Real.exp (-β*A) ^ ((occupied σ).card - C * E.card) := by
  refine (grouped_norm X β J K g f l E σ M).trans
    ((Finset.sum_le_sum (fun u _ => fixed_bound X β J K g f l E σ u hb ha hk hc)).trans ?_)
  rw [← Finset.sum_mul,independent_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (stars_bound X β J l M hb hj hjb) (edges_bound X β g f E M hb hg hf hs)
      (Finset.sum_nonneg fun z _ => edge_term_nonneg X β g f E z)
      (pow_nonneg (ratio_range hb hB).1 _)) (by positivity)

end
end PolymerGas.Point
