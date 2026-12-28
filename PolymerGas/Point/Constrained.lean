import PolymerGas.Point.Products

namespace PolymerGas.Point
open scoped Classical
noncomputable section

theorem constrained_product {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (P : I → A → Prop) [∀ i b, Decidable (P i b)] (w : I → A → ℝ) :
    (∑ a : I → A, if ∀ i, P i (a i) then ∏ i, w i (a i) else 0) =
      ∏ i, ∑ b : A, if P i b then w i b else 0 := by
  rw [Fintype.prod_sum (fun i b => if P i b then w i b else 0)]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ∀ i, P i (a i)
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    simp only [h, if_false]
    have hz : (if P i (a i) then w i (a i) else 0) = 0 := if_neg hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]

end
end PolymerGas.Point
