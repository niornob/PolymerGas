import PolymerGas.Activity.TestChain
import PolymerGas.Activity.PhysicalKP
import PolymerGas.Cluster.Change

/-! Charge the perturbation of a small gas separately to each member
of a test family, without requiring the members to bound individually. -/

namespace PolymerGas.Activity
open Cubical Cluster
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}

variable (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)
    (z : Electric T N D L p → ℂ) (v : Magnetic T N D L q → ℂ)
    [Fintype (Electric T N D L p)] [Fintype (Magnetic T N D L q)]
    {b : ℝ} (hb : 0 < b) (ht : b ≤ threshold D)
    (he : RootBound supp z D b) (hm : RootBound supp v D b)

include hb ht he hm in
theorem single_change (a : Test N M D L p q) :
    changeCost (Sum.elim z v) (Sum.elim siteSize siteSize) (multiplier h hp hq a) ≤
      testSize T a := by
  let w := multiplier (T := T) h hp hq a
  have bound (i) : ‖1 - w i‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [show ‖w i‖ ≤ 1 from multiplier_norm h hp hq a i]
  rw [changeCost,Fintype.sum_sum_type]
  simp only [← mul_assoc]
  have row {k : ℤ} (A : Finset (Site D L k m))
      (hr : ∀ i, w (.inl i) ≠ 1 → Reaches A (supp i))
      (hs : ∀ i, w (.inr i) ≠ 1 → Reaches A (supp i)) :
      (∑ i, ‖1 - w (.inl i)‖ * ‖z i‖ * Real.exp (2 * siteSize i)) +
      (∑ i, ‖1 - w (.inr i)‖ * ‖v i‖ * Real.exp (2 * siteSize i)) ≤ (A.card : ℝ) := by
    refine (add_le_add (interaction_sum supp z A he hb ht Finset.univ
      (fun i => ‖1 - w (.inl i)‖) (fun i _ => bound _) ?_)
      (interaction_sum supp v A hm hb ht Finset.univ
      (fun i => ‖1 - w (.inr i)‖) (fun i _ => bound _) ?_)).trans_eq (add_halves _)
    · exact fun i _ hi => hr i fun e => hi (by simp [e])
    · exact fun i _ hi => hs i fun e => hi (by simp [e])
  cases a with
  | inl x => exact row _ (exclude_reaches x) (test_magnetic h hq x)
  | inr y => exact row _ (test_electric h hp y) (exclude_reaches y)

def familyMultiplier (S : Finset (Test N M D L p q)) (i : Labels T N D L p q) :=
  ∏ a ∈ S, multiplier h hp hq a i

omit [Fintype (Electric T N D L p)] [Fintype (Magnetic T N D L q)] in
theorem family_norm (S : Finset (Test N M D L p q)) (i : Labels T N D L p q) :
    ‖familyMultiplier h hp hq S i‖ ≤ 1 := by
  rw [familyMultiplier,norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun a _ => multiplier_norm h hp hq a i)

include hb ht he hm in
theorem marked_change (S : Finset (Test N M D L p q)) :
    changeCost (Sum.elim z v) (Sum.elim siteSize siteSize) (familyMultiplier h hp hq S) ≤
      ∑ a ∈ S, testSize T a := by
  refine le_trans ?_ (Finset.sum_le_sum (fun a _ => single_change h hp hq z v hb ht he hm a))
  unfold changeCost
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (multiplier_change S (fun a => multiplier h hp hq a i) (fun a => multiplier_norm h hp hq a i))
    (by positivity)

include hb ht he hm in
theorem log_change (S : Finset (Test N M D L p q)) :
    ‖clusterLog (pairKernel h hp T N L) (change (Sum.elim z v) (familyMultiplier h hp hq S)) -
      clusterLog (pairKernel h hp T N L) (Sum.elim z v)‖ ≤ ∑ a ∈ S, testSize T a :=
  (quantum_change _ _ _ _
    (mixed_symm _ _ _ separated_symm separated_symm)
    (mixed_bound _ _ _ (fun x y => (pairPhase_norm h hp x y).le))
    (rooted_kp h hp hq z v hb ht he hm) (family_norm h hp hq S)).trans
      (marked_change h hp hq z v hb ht he hm S)

end
end PolymerGas.Activity
