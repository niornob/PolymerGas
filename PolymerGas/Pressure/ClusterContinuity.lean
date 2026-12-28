import PolymerGas.Cluster.Expansion
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! A positive cost per label turns the tail by total cost into a summable uniform estimate by tuple length. -/

namespace PolymerGas.Pressure
open Cluster
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (a : P → ℝ) {δ C : ℝ}

def TailBound (z : P → ℂ) (C : ℝ) :=
  ∀ b : ℝ, Summable (tailTerm ζ z a b) ∧ ∑' n, tailTerm ζ z a b n ≤ C * Real.exp (-b)

theorem coefficient_bound (z : P → ℂ) (ha : ∀ i, δ ≤ a i) (hC : 0 ≤ C)
    (ht : TailBound ζ a z C) (n : ℕ) :
    ‖logCoeff ζ z n‖ ≤ C * Real.exp (-δ)^n := by
  cases n with
  | zero => simp [logCoeff,connectedSum_zero,hC]
  | succ n =>
    let b := ((n+1 : ℕ):ℝ) * δ
    have hu (u : Fin (n+1) → P) (_ : u ∈ Finset.univ) : b ≤ ∑ i, a (u i) := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,b]
        using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha (u i))
    have he : Real.exp (-δ)^(n+1) = Real.exp (-b) := by
      rw [← Real.exp_nat_mul,mul_neg]
    rw [he]
    refine le_trans ?_ (ht b).2
    have hn (k : ℕ) : 0 ≤ tailTerm ζ z a b k := by unfold tailTerm; positivity
    refine le_trans ?_ ((ht b).1.le_tsum n (fun k _ => hn k))
    rw [logCoeff,connectedSum,norm_mul,norm_inv,Complex.norm_natCast,tailTerm,
      Finset.filter_true_of_mem hu]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem cluster_continuous {E : Type} [TopologicalSpace E] {U : Set E} (z : E → P → ℂ)
    (hz : ∀ i, ContinuousOn (fun s => z s i) U)
    (hd : 0 < δ) (ha : ∀ i, δ ≤ a i) (hC : 0 ≤ C)
    (ht : ∀ s ∈ U, TailBound ζ a (z s) C) :
    ContinuousOn (fun s => clusterLog ζ (z s)) U := by
  have hs := (summable_geometric_of_lt_one (Real.exp_pos (-δ)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))).mul_left C
  refine continuousOn_tsum (f := fun n s => logCoeff ζ (z s) n) ?_ hs
    (fun n s h => coefficient_bound ζ a (z s) ha hC (ht s h) n)
  intro n
  unfold logCoeff connectedSum connectedWeight
  apply continuousOn_const.mul
  apply continuousOn_finset_sum
  intro u _
  exact (continuousOn_finset_prod _ (fun i _ => hz (u i))).mul continuousOn_const

end
end PolymerGas.Pressure
