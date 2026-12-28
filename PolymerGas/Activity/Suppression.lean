import PolymerGas.Activity.Total
import PolymerGas.Activity.PhysicalKP
import PolymerGas.Activity.SmallMass

/-! The two absolute sums in Theorem 4.3(ii), with volume constant
`2^(D+1)`. The estimate counts occurrences, including repeated labels. -/

namespace PolymerGas.Activity
open Cubical Cluster
open scoped Classical
noncomputable section

def Bounds {I : Type} [Fintype I] (K : I → I → ℂ) (z : I → ℂ) (a : I → ℝ)
    (D L m : ℕ) : Prop :=
  KP K z a ∧ Summable (logCoeff K z) ∧ Complex.exp (clusterLog K z) = partition K z ∧
  partition K z ≠ 0 ∧
  (∀ x, Summable (markedTerm K z a x) ∧
    ∑' n, markedTerm K z a x n ≤ ‖z x‖ * Real.exp (2*a x)) ∧
  ∀ n : ℕ, Summable (tailTerm K z a n) ∧
    ∑' j, tailTerm K z a n j ≤ 2^(D+1)*(L:ℝ)^D*m*Real.exp (-(n:ℝ))

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}

variable (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)
    (z : Electric T N D L p → ℂ) (v : Magnetic T N D L q → ℂ)
    [Fintype (Electric T N D L p)] [Fintype (Magnetic T N D L q)]
    {b : ℝ} (hb : 0 < b) (ht : b ≤ threshold D)
    (he : RootBound supp z D b) (hm : RootBound supp v D b)


theorem small_partition :
    partition (pairKernel h hp T N L) (Sum.elim z v) =
      ∑ s : {s : Finset (Electric T N D L p) // Gas.Good separated s},
        ∑ t : {t : Finset (Magnetic T N D L q) // Gas.Good separated t},
          (∏ a ∈ s.val, z a) * (∏ c ∈ t.val, v c) *
            ∏ a ∈ s.val, ∏ c ∈ t.val, pairPhase h hp a c :=
  mixed_families separated separated z v (pairPhase h hp) separated_symm separated_symm
    separated_irrefl separated_irrefl

include hq hb ht he hm in
theorem suppression :
    Bounds (pairKernel h hp T N L) (Sum.elim z v) (Sum.elim siteSize siteSize) D L m := by
  let K := pairKernel h hp T N L
  have hk := rooted_kp h hp hq z v hb ht he hm
  have hs : ∀ i j, K i j = K j i :=
    mixed_symm separated separated (pairPhase h hp) separated_symm separated_symm
  have hd : ∀ i j, ‖1 + K i j‖ ≤ 1 :=
    mixed_bound separated separated (pairPhase h hp) (fun x y => (pairPhase_norm h hp x y).le)
  obtain ⟨_,hl,hex,hne,htail⟩ := kp_expansion K _ _ hs hd hk
  refine ⟨hk,hl,hex,hne,general_marked K _ _ hs hd hk,fun n => ⟨(htail n).1,?_⟩⟩
  refine (htail n).2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [Fintype.sum_sum_type]
  have hz := total_mass supp z he hb ht Finset.univ 0
    (fun i _ => Finset.card_pos.mpr (supp_nonempty i))
  have hv := total_mass supp v hm hb ht Finset.univ 0
    (fun i _ => Finset.card_pos.mpr (supp_nonempty i))
  simp only [pow_zero,mul_one] at hz hv
  exact (add_le_add hz hv).trans_eq (by unfold volume; ring)

end
end PolymerGas.Activity
