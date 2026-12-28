import PolymerGas.Cluster.TreeCount
import PolymerGas.Cluster.TreeSeries

/-! Abstract finite-polymer Kotecký–Preiss theorem. -/

namespace PolymerGas.Cluster
noncomputable section

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)

theorem height_bound_trees (hs : ∀ x y, ζ x y = ζ y x) : HeightBound ζ z a := by
  intro x s
  let N := s.sup id
  have sub : s ⊆ Finset.range (N+1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  refine ⟨N, (Finset.sum_le_sum fun i _ => root_le_coeff ζ z a hs i x).trans ?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => treeCoeff_nonneg _ (branch_nonneg ζ z a) _ _)).trans
    (partial_tree _ (branch_nonneg ζ z a) N x)

theorem general_marked (hs : ∀ x y, ζ x y = ζ y x) (hb : ∀ x y, ‖1 + ζ x y‖ ≤ 1)
    (hk : KP ζ z a) (x : P) :
    Summable (markedTerm ζ z a x) ∧
      ∑' n, markedTerm ζ z a x n ≤ ‖z x‖ * Real.exp (2 * a x) :=
  marked_converges ζ z a (marked_of_height ζ z a hb hk (height_bound_trees ζ z a hs)) x

/-- Diagonal exclusion is needed only to make the partition sum a polynomial. -/
theorem kp_expansion (hs : ∀ x y, ζ x y = ζ y x) (hb : ∀ x y, ‖1 + ζ x y‖ ≤ 1)
    (hk : KP ζ z a) :
    Marked ζ z a ∧ Summable (logCoeff ζ z) ∧ Complex.exp (clusterLog ζ z) = partition ζ z ∧
    partition ζ z ≠ 0 ∧ ∀ b : ℝ, Summable (tailTerm ζ z a b) ∧
      ∑' n, tailTerm ζ z a b n ≤ (∑ x, ‖z x‖ * Real.exp (2 * a x)) * Real.exp (-b) :=
  expansion_of_height ζ z a hb hk (height_bound_trees ζ z a hs)

end
end PolymerGas.Cluster
