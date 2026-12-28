import PolymerGas.Point.Replies
import PolymerGas.Point.AnswerCount

/-! The decision tree is counted by Pascal recursion. Each of the two query types has its own budget. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {X I J A B : Type} [DecidableEq I] [DecidableEq J]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def records (A : Type) [Fintype A] (p k : ℕ) := p.choose k * Fintype.card A ^ k

omit [DecidableEq A] in
theorem records_step (A : Type) [Fintype A] (p k : ℕ) :
    records A (p+1) (k+1) = records A p (k+1) + Fintype.card A * records A p k := by
  simp only [records,Nat.choose_succ_succ',pow_succ]
  ring

omit [DecidableEq J] [DecidableEq B] in
theorem decision_step {P : Survey X I A} {Q : Survey X J B}
    {s : Finset X} {p q k f : ℕ} (h : Separates P Q s)
    (w : Within P s p k) (v : Within Q s q f) {i : I} (hi : Varies P s i)
    (ih : ∀ (R : Survey X I A) (t : Finset X) (m n : ℕ), m < p →
      Separates R Q t → Within R t m n → Within Q t q f →
      t.card ≤ records A m n * records B q f) :
    s.card ≤ records A p k * records B q f := by
  obtain ⟨hk,hp⟩ := varies_pos w hi
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [records_step,add_mul,mul_assoc]
  refine answer_count s (fun x => P.answer x i) _ _ ?_ ?_
  · exact ih _ _ _ _ p.lt_succ_self (separates_fiber h i none) (within_no w hi)
      (within_subset v (Finset.filter_subset _ _))
  · intro a
    exact ih _ _ _ _ p.lt_succ_self (separates_fiber h i (some a)) (within_yes w hi a)
      (within_subset v (Finset.filter_subset _ _))

theorem decision_count [Nonempty A] [Nonempty B] {P : Survey X I A} {Q : Survey X J B}
    {s : Finset X} {p q k f : ℕ} (h : Separates P Q s)
    (w : Within P s p k) (v : Within Q s q f) :
    s.card ≤ records A p k * records B q f := by
  by_cases hs : s.Nonempty
  · by_cases hn : 1 < s.card
    · rcases h s (Finset.Subset.refl _) hn with ⟨i,hi⟩ | ⟨j,hj⟩
      · refine decision_step h w v hi ?_
        intro R t m n hm ht hr hv
        exact decision_count ht hr hv
      · rw [mul_comm]
        refine decision_step (separates_swap h) v w hj ?_
        intro R t m n hm ht hr hv
        rw [mul_comm]
        exact decision_count (separates_swap ht) hv hr
    · refine (le_of_not_gt hn).trans ?_
      exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (within_le w hs))
        (pow_pos Fintype.card_pos _)) (Nat.mul_pos (Nat.choose_pos (within_le v hs))
        (pow_pos Fintype.card_pos _))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
termination_by p + q
decreasing_by all_goals omega

end
end PolymerGas.Point
