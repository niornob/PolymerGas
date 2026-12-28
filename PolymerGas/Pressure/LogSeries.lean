import PolymerGas.Pressure.DiagonalBound
import PolymerGas.Cluster.Correction
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

namespace PolymerGas.Pressure
open Filter Topology Metric Cluster
open scoped Classical
noncomputable section

/-- The two summands retain their own indices. The reference term is finite. -/
structure LogSeries (E : Type) where
  reference : E → ℂ
  connected : E → ℕ → ℂ
  mass : E → ℕ → ℝ
  dominates : ∀ x n, ‖connected x n‖ ≤ mass x n
  correction : E → ℂ

variable {E : Type}

def LogSeries.term (S : LogSeries E) (x : E) :=
  Sum.elim (S.connected x) (logTerm (S.correction x))

structure AbsoluteLog (S : LogSeries E) (U : Set E) (v : ℂ) (P : E → ℂ) (δ B : ℝ) : Prop where
  rate : ∀ x ∈ U, ∀ n : ℕ, S.mass x n ≤ B * Real.exp (-δ)^n
  tuples : ∀ x ∈ U, Summable (S.mass x)
  small : ∀ x ∈ U, ‖S.correction x‖ ≤ 1/2
  absolute : ∀ x ∈ U, Summable (fun i => ‖S.term x i‖)
  value : ∀ x ∈ U, HasSum (S.term x) (v * P x - S.reference x)
  uniform : TendstoUniformlyOn (fun t : Finset (ℕ ⊕ ℕ) => fun x => ∑ i ∈ t, S.term x i)
    (fun x => v * P x - S.reference x) atTop U
  uniformAbs : TendstoUniformlyOn
    (fun t : Finset (ℕ ⊕ ℕ) => fun x => ∑ i ∈ t, ‖S.term x i‖)
    (fun x => ∑' i, ‖S.term x i‖) atTop U

theorem log_term_geometric {R : ℂ} (h : ‖R‖ ≤ 1/2) (n : ℕ) :
    ‖logTerm R n‖ ≤ (1/2 : ℝ)^n := by
  rw [logTerm,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    norm_pow,Complex.norm_natCast]
  have hn : (1:ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact (div_le_self (by positivity) hn).trans
    ((pow_le_pow_left₀ (norm_nonneg _) h _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)))

/-- Absolute ordered-tuple weights after summing connected graphs, before
any cancellation between ordered tuples. -/
def tupleMass {I : Type} [Fintype I] (K : I → I → ℂ) (z : I → ℂ) (n : ℕ) :=
  (n.factorial : ℝ)⁻¹ * ∑ u : Fin n → I, ‖connectedWeight K z u‖

theorem tuple_dominates {I : Type} [Fintype I] (K : I → I → ℂ) (z : I → ℂ) (n : ℕ) :
    ‖logCoeff K z n‖ ≤ tupleMass K z n := by
  rw [logCoeff,connectedSum,norm_mul,norm_inv,Complex.norm_natCast,tupleMass]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem mass_bound {I : Type} [Fintype I] (K : I → I → ℂ) (z : I → ℂ)
    (a : I → ℝ) {C δ : ℝ} (ha : ∀ i, δ ≤ a i) (hC : 0 ≤ C)
    (ht : ∀ n : ℕ, Summable (tailTerm K z a (n*δ)) ∧
      ∑' j, tailTerm K z a (n*δ) j ≤ C * Real.exp (-(n*δ))) (n : ℕ) :
    tupleMass K z n ≤ C * Real.exp (-δ)^n := by
  cases n with
  | zero => simp [tupleMass,connectedWeight,phi,hC]
  | succ n =>
    have hu (u : Fin (n+1) → I) (_ : u ∈ Finset.univ) : ((n+1 : ℕ) : ℝ)*δ ≤ ∑ i, a (u i) := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha (u i))
    rw [← Real.exp_nat_mul,mul_neg]
    refine le_trans ?_ (ht (n+1)).2
    have hn (k : ℕ) : 0 ≤ tailTerm K z a ((n+1 : ℕ)*δ) k := by unfold tailTerm; positivity
    refine le_trans ?_ ((ht (n+1)).1.le_tsum n (fun k _ => hn k))
    rw [tupleMass,tailTerm,Finset.filter_true_of_mem hu]

end
end PolymerGas.Pressure
