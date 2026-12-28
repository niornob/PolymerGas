import PolymerGas.Cluster.Projection

/-! Sum the weights of families that contain at least one marked label.
Use the product over the surviving labels to avoid a factor for each root. -/

namespace PolymerGas.Thermal
open scoped Classical
noncomputable section

variable {I : Type} (s : Finset I) (a : I → ℝ) (P : I → Prop)
    (ha : ∀ i, 0 ≤ a i)

include ha in
theorem all_families :
    (∑ t ∈ s.powerset, ∏ i ∈ t, a i) ≤ Real.exp (∑ i ∈ s, a i) := by
  rw [← Finset.prod_one_add,Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => add_nonneg zero_le_one (ha i))
    (fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _)

include ha in
theorem marked_families :
    (∑ t ∈ s.powerset, if ∃ i ∈ t, P i then ∏ i ∈ t, a i else 0) ≤
      (∑ i ∈ s.filter P, a i) * Real.exp (∑ i ∈ s, a i) := by
  let b := fun i => if P i then 0 else a i
  have he (t : Finset I) :
      (if ∃ i ∈ t, P i then ∏ i ∈ t, a i else 0) =
        (∏ i ∈ t, a i) - ∏ i ∈ t, b i := by
    split
    · next h =>
      obtain ⟨i,hi,hp⟩ := h
      rw [Finset.prod_eq_zero hi (show b i = 0 from if_pos hp),sub_zero]
    · next h =>
      have hb : ∀ i ∈ t, b i = a i := fun i hi => if_neg (fun hp => h ⟨i,hi,hp⟩)
      rw [Finset.prod_congr rfl hb,sub_self]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.prod_one_add,← Finset.prod_one_add]
  let A := fun t : Finset I => ∏ i ∈ t, (1 + a i)
  let B := fun t : Finset I => ∏ i ∈ t, (1 + b i)
  have hp (t) : 0 ≤ A t := Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (ha i)
  have ht (t) : A t - B t ≤ (∑ i ∈ t.filter P, a i) * A t := by
    induction t using Finset.induction_on with
    | empty => simp [A,B]
    | @insert i t hi ih =>
      have hi' : 0 ≤ 1 + a i := add_nonneg zero_le_one (ha i)
      have ih' := mul_le_mul_of_nonneg_left ih hi'
      change (∏ j ∈ insert i t, (1+a j)) - (∏ j ∈ insert i t, (1+b j)) ≤
        _ * (∏ j ∈ insert i t, (1+a j))
      rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.filter_insert]
      change (1+a i)*A t - (1+b i)*B t ≤ _ * ((1+a i)*A t)
      split
      · next h =>
        rw [Finset.sum_insert (fun h' => hi (Finset.mem_filter.mp h').1),
          show b i = 0 from if_pos h]
        have hn := mul_nonneg (Finset.sum_nonneg (s := t.filter P) (fun j _ => ha j)) (hp t)
        nlinarith [mul_nonneg (sq_nonneg (a i)) (hp t),mul_nonneg (ha i) hn]
      · next h =>
        rw [show b i = a i from if_neg h]
        linarith
  refine (ht s).trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg (fun i _ => ha i)))
  simpa only [A,Finset.prod_one_add] using all_families s a ha

end
end PolymerGas.Thermal
