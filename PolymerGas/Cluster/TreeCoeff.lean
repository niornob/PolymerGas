import PolymerGas.Cluster.Majorant

/-! A scalar majorant for the tree sum with n vertices besides its root.
One branch contains a specified position. -/

namespace PolymerGas.Cluster
noncomputable section

variable {P : Type} [Fintype P] (K : P → P → ℝ)

def treeCoeff : ℕ → P → ℝ
  | 0, _ => 1
  | n+1, x => ∑ j : Fin (n+1), ((j.val + 1 : ℝ) *
      (∑ y, K x y * treeCoeff j.val y) * treeCoeff (n-j.val) x) / (n + 1 : ℝ)
termination_by n _ => n
decreasing_by all_goals omega

def limb (n : ℕ) (x : P) := ∑ y, K x y * treeCoeff K n y

theorem treeCoeff_succ (n : ℕ) (x : P) :
    treeCoeff K (n+1) x = ∑ j ∈ Finset.range (n+1),
      ((j + 1 : ℝ) * limb K j x * treeCoeff K (n-j) x) / (n + 1 : ℝ) := by
  rw [treeCoeff, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem treeCoeff_nonneg (hk : ∀ x y, 0 ≤ K x y) (n : ℕ) (x : P) :
    0 ≤ treeCoeff K n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases n with
    | zero => simp [treeCoeff]
    | succ n =>
      rw [treeCoeff_succ]
      refine Finset.sum_nonneg fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hb : 0 ≤ limb K j x :=
        Finset.sum_nonneg fun y _ => mul_nonneg (hk x y) (ih j hj' y)
      have ht := ih (n-j) (by omega) x
      positivity

theorem limb_nonneg (hk : ∀ x y, 0 ≤ K x y) (n : ℕ) (x : P) : 0 ≤ limb K n x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hk _ _) (treeCoeff_nonneg _ hk _ _)

end
end PolymerGas.Cluster
