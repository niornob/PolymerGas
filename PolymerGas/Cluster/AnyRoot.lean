import PolymerGas.Cluster.Expansion

/-! A common majorant for every choice of the marked position. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)

def rootMajor (x : P) (n : ℕ) :=
  site z a x * treeCoeff (branch ζ z a) n x

theorem rootMajor_nonneg (x : P) (n : ℕ) : 0 ≤ rootMajor ζ z a x n :=
  mul_nonneg (site_nonneg _ _ _) (treeCoeff_nonneg _ (branch_nonneg _ _ _) _ _)

theorem rootMajor_bound (hk : KP ζ z a) (x : P) (s : Finset ℕ) :
    (∑ n ∈ s, rootMajor ζ z a x n) ≤ ‖z x‖ * Real.exp (2 * a x) := by
  let N := s.sup id
  have sub : s ⊆ Finset.range (N+1) := fun _ hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  unfold rootMajor site
  rw [← Finset.mul_sum, two_mul, Real.exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => treeCoeff_nonneg _ (branch_nonneg ζ z a) _ _)).trans
    ((partial_tree _ (branch_nonneg ζ z a) N x).trans (kp_height ζ z a hk N x))

theorem any_root (hs : ∀ x y, ζ x y = ζ y x) (hb : ∀ x y, ‖1 + ζ x y‖ ≤ 1)
    (ha : ∀ x, 0 ≤ a x) {n : ℕ} (r : Fin (n+1)) (x : P) :
    (∑ u : Fin (n+1) → P with u r = x, ‖connectedWeight ζ z u‖) ≤
      (n.factorial : ℝ) * rootMajor ζ z a x n := by
  have hu : Finset.univ.filter (fun u : Fin (n+1) → P => u r = x) =
      assignments Finset.univ r x := by
    ext u
    simp [assignments, Finset.mem_erase]
  rw [hu]
  calc
    _ ≤ site z a x * total ζ z a Finset.univ r x := by
      rw [total, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hm => ?_
      calc
        _ ≤ tilted ζ z a u :=
          le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr
            (Finset.sum_nonneg fun _ _ => ha _))
        _ ≤ _ := by
          rw [tilted_product, ← Finset.prod_erase_mul _ _ (Finset.mem_univ r), assign_root hm]
          unfold rooted site
          rw [← mul_assoc, mul_comm _ (‖z x‖ * Real.exp (a x))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (cluster_tree ζ hb u Finset.univ_nonempty)
              (Finset.prod_nonneg fun _ _ => by positivity)) (by positivity)
    _ ≤ _ := by
      rw [rootMajor, mul_left_comm (n.factorial : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (total_bound ζ z a hs n _ _ (Finset.mem_univ r) (by simp) x) (site_nonneg _ _ _)

end
end PolymerGas.Cluster
