import PolymerGas.Cluster.PositiveExp
import PolymerGas.Cluster.TreeCoeff

/-! The distinguished-branch recurrence gives an exponential generating function. -/

namespace PolymerGas.Cluster
open PowerSeries
noncomputable section

variable {P : Type} [Fintype P] (K : P → P → ℝ)

def treeSeries (x : P) := PowerSeries.mk fun n => treeCoeff K n x

def limbSeries (x : P) : PowerSeries ℝ := PowerSeries.mk fun
  | 0 => 0
  | j+1 => limb K j x

theorem limb_succ (x : P) (n : ℕ) : coeff (n+1) (limbSeries K x) = limb K n x := by
  rw [limbSeries,coeff_mk]

theorem tree_derivative (x : P) :
    derivative ℝ (treeSeries K x) = derivative ℝ (limbSeries K x) * treeSeries K x := by
  ext n
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (derivative ℝ (limbSeries K x)) * coeff j (treeSeries K x))]
  simp only [treeSeries, coeff_derivative, coeff_mk, limb_succ]
  rw [treeCoeff_succ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_mul_cancel₀ _ (by positivity), mul_comm (limb K j x)]

theorem tree_exp (x : P) (n m : ℕ) (h : n ≤ m) :
    treeCoeff K n x = coeff n (expPart (limbSeries K x) m) := by
  have ht : constantCoeff (treeSeries K x) = 1 := by rw [treeSeries,constantCoeff_mk,treeCoeff]
  have hl : constantCoeff (limbSeries K x) = 0 := by rw [limbSeries,constantCoeff_mk]
  simpa only [treeSeries,coeff_mk] using formal_exp_coeff _ _ ht hl (tree_derivative K x) n m h

theorem partial_tree (hk : ∀ x y, 0 ≤ K x y) (N : ℕ) (x : P) :
    (∑ n ∈ Finset.range (N+1), treeCoeff K n x) ≤ height K N x := by
  induction N generalizing x with
  | zero => simp [treeCoeff,height]
  | succ N ih =>
    have hl (i : ℕ) : 0 ≤ coeff i (limbSeries K x) := by
      cases i with
      | zero => rw [coeff_zero_eq_constantCoeff_apply,limbSeries,constantCoeff_mk]
      | succ i => rw [limb_succ]; exact limb_nonneg _ hk _ _
    calc
      _ = ∑ n ∈ Finset.range (N+1+1), coeff n (expPart (limbSeries K x) (N+1)) :=
        Finset.sum_congr rfl fun n hn => tree_exp K x n _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
      _ ≤ _ := by
        refine (partial_exp_le _ hl _ _).trans ?_
        rw [height, Real.exp_le_exp, Finset.sum_range_succ']
        have h0 : coeff 0 (limbSeries K x) = 0 := by rw [limbSeries,coeff_mk]
        simp only [limb_succ, h0, add_zero, limb]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih y) (hk x y)

end
end PolymerGas.Cluster
