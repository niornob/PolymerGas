import PolymerGas.Cluster.TreeBound
import PolymerGas.Cluster.Marked

/-! The marked estimate reduces to a bound on the positive
tree sum with vertex zero fixed and its activity omitted. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)

def rootTerm (x : P) (n : ℕ) := (n.factorial : ℝ)⁻¹ *
  ∑ u : Fin (n+1) → P with u 0 = x,
    (∑ t ∈ trees Finset.univ, ∏ e ∈ t, ‖edgeWeight ζ u e‖) *
    ∏ i : Fin n, (‖z (u i.succ)‖ * Real.exp (a (u i.succ)))

theorem marked_tree (hb : ∀ x y, ‖1 + ζ x y‖ ≤ 1) (x : P) (n : ℕ) :
    markedTerm ζ z a x n ≤ ‖z x‖ * Real.exp (a x) * rootTerm ζ z a x n := by
  rw [markedTerm, rootTerm, mul_left_comm (‖z x‖ * Real.exp (a x))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hx : u 0 = x := (Finset.mem_filter.mp hu).2
  rw [tilted_product, Fin.prod_univ_succ, hx, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right (cluster_tree ζ hb u Finset.univ_nonempty)
    (Finset.prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

/-- Proved in Expansion.height_bound_trees for symmetric pair weights. -/
def HeightBound : Prop := ∀ (x : P) (s : Finset ℕ), ∃ j : ℕ,
  ∑ n ∈ s, rootTerm ζ z a x n ≤ height (branch ζ z a) j x

theorem marked_of_height (hb : ∀ x y, ‖1 + ζ x y‖ ≤ 1)
    (hk : KP ζ z a) (hc : HeightBound ζ z a) : Marked ζ z a := by
  intro x s
  obtain ⟨j,hj⟩ := hc x s
  refine (Finset.sum_le_sum fun n _ => marked_tree ζ z a hb x n).trans ?_
  rw [← Finset.mul_sum, two_mul, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hj.trans (kp_height ζ z a hk j x)) (by positivity)

/-- Combine the finite tree bound and the analytic estimates. See kp_expansion
for the theorem with the tree premise discharged. -/
theorem expansion_of_height (hb : ∀ x y, ‖1 + ζ x y‖ ≤ 1)
    (hk : KP ζ z a) (hc : HeightBound ζ z a) :
    Marked ζ z a ∧ Summable (logCoeff ζ z) ∧ Complex.exp (clusterLog ζ z) = partition ζ z ∧
    partition ζ z ≠ 0 ∧ ∀ b : ℝ, Summable (tailTerm ζ z a b) ∧
      ∑' n, tailTerm ζ z a b n ≤ (∑ x, ‖z x‖ * Real.exp (2 * a x)) * Real.exp (-b) := by
  have hm := marked_of_height ζ z a hb hk hc
  have ha (x : P) : 0 ≤ a x := le_trans (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le) (hk x)
  have hl := marked_log ζ z a ha hm
  exact ⟨hm, hl, exp_clusterLog ζ z hl, partition_ne_zero ζ z hl, cluster_tail ζ z a hm⟩

end
end PolymerGas.Cluster
