import PolymerGas.Cluster.Partition
import PolymerGas.Cluster.Majorant

/-! A marked bound formulated with finite partial sums. This separates the
combinatorial estimate from convergence of the unmarked logarithm. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ)

def tilted {n : ℕ} (u : Fin n → P) :=
  ‖connectedWeight ζ z u‖ * Real.exp (∑ i, a (u i))

def markedTerm (x : P) (n : ℕ) := (n.factorial : ℝ)⁻¹ *
  ∑ u : Fin (n+1) → P with u 0 = x, tilted ζ z a u

def Marked : Prop := ∀ (x : P) (s : Finset ℕ),
  ∑ n ∈ s, markedTerm ζ z a x n ≤ ‖z x‖ * Real.exp (2 * a x)

def tailTerm (b : ℝ) (n : ℕ) := ((n+1).factorial : ℝ)⁻¹ *
  ∑ u : Fin (n+1) → P with b ≤ ∑ i, a (u i), ‖connectedWeight ζ z u‖

omit [Fintype P] in
theorem tilted_product {n : ℕ} (u : Fin n → P) :
    tilted ζ z a u = ‖phi ζ u Finset.univ‖ * ∏ i, (‖z (u i)‖ * Real.exp (a (u i))) := by
  rw [tilted, connectedWeight, norm_mul, norm_prod, Real.exp_sum, Finset.prod_mul_distrib]
  ring

theorem marked_total (n : ℕ) :
    ∑ x, markedTerm ζ z a x n =
      (n.factorial : ℝ)⁻¹ * ∑ u : Fin (n+1) → P, tilted ζ z a u := by
  unfold markedTerm
  rw [← Finset.mul_sum]
  congr 1
  have maps : ∀ u ∈ (Finset.univ : Finset (Fin (n+1) → P)), u 0 ∈ Finset.univ :=
    fun u _ => Finset.mem_univ _
  exact Finset.sum_fiberwise_of_maps_to maps _

theorem tail_majorized (b : ℝ) (n : ℕ) :
    tailTerm ζ z a b n ≤ (∑ x, markedTerm ζ z a x n) * Real.exp (-b) := by
  rw [marked_total, tailTerm, mul_assoc]
  have hfac : (n.factorial : ℝ) ≤ ((n+1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  refine mul_le_mul (inv_anti₀ (by positivity) hfac)
    ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [tilted, mul_assoc, ← Real.exp_add]
    split
    · apply le_mul_of_one_le_right (norm_nonneg _)
      exact Real.one_le_exp_iff.mpr (by linarith)
    · exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem marked_converges (hm : Marked ζ z a) (x : P) :
    Summable (markedTerm ζ z a x) ∧
      ∑' n, markedTerm ζ z a x n ≤ ‖z x‖ * Real.exp (2 * a x) := by
  have h : Summable (markedTerm ζ z a x) := summable_of_sum_le (fun n =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)) (hm x)
  exact ⟨h, h.tsum_le_of_sum_le (hm x)⟩

theorem cluster_tail (hm : Marked ζ z a) (b : ℝ) :
    Summable (tailTerm ζ z a b) ∧
      ∑' n, tailTerm ζ z a b n ≤ (∑ x, ‖z x‖ * Real.exp (2 * a x)) * Real.exp (-b) := by
  have hb (s : Finset ℕ) : ∑ n ∈ s, tailTerm ζ z a b n ≤
      (∑ x, ‖z x‖ * Real.exp (2 * a x)) * Real.exp (-b) := by
    refine (Finset.sum_le_sum fun n _ => tail_majorized ζ z a b n).trans ?_
    rw [← Finset.sum_mul, Finset.sum_comm]
    exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun x _ => hm x s) (Real.exp_pos _).le
  have h := summable_of_sum_le (f := tailTerm ζ z a b)
    (fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hb
  exact ⟨h, h.tsum_le_of_sum_le hb⟩

theorem marked_log (ha : ∀ x, 0 ≤ a x) (hm : Marked ζ z a) :
    Summable (logCoeff ζ z) := by
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_norm ((cluster_tail ζ z a hm 0).1.of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_)
  rw [logCoeff, connectedSum, norm_mul, norm_inv, Complex.norm_natCast, tailTerm,
    Finset.filter_true_of_mem (fun u _ => Finset.sum_nonneg fun i _ => ha (u i))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

end
end PolymerGas.Cluster
