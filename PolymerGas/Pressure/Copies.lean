import PolymerGas.Quantum.Kernels

/-! Independent copies of a transfer kernel give the product of their traces.
The number of copies can be any finite cardinal. -/

namespace PolymerGas.Pressure
open Matrix Quantum
open scoped Classical
noncomputable section

variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]

theorem split_sum (e : I ≃ (B → J)) (f : I → ℂ) (g : B → J → ℂ)
    (h : ∀ i, f i = ∏ b, g b (e i b)) :
    ∑ i, f i = ∏ b, ∑ j, g b j := by
  rw [Fintype.prod_sum g]
  exact Fintype.sum_equiv e _ _ fun i => h i

theorem copies_pow [DecidableEq I] [DecidableEq J] (e : I ≃ (B → J))
    (A : Matrix I I ℂ) (D : Matrix J J ℂ)
    (h : ∀ i j, A i j = ∏ b, D (e i b) (e j b)) (M : ℕ) (i j : I) :
    (A^(M+1)) i j = ∏ b, (D^(M+1)) (e i b) (e j b) := by
  induction M generalizing i j with
  | zero => simpa only [zero_add,pow_one] using h i j
  | succ M ih =>
    rw [pow_succ A (M+1),pow_succ D (M+1),Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    refine split_sum e _ (fun b t => (D^(M+1)) (e i b) t * D t (e j b)) ?_
    intro t
    rw [ih,h,Finset.prod_mul_distrib]

theorem copies_trace [DecidableEq I] [DecidableEq J] (e : I ≃ (B → J))
    (A : Matrix I I ℂ) (D : Matrix J J ℂ)
    (h : ∀ i j, A i j = ∏ b, D (e i b) (e j b)) (M : ℕ) [NeZero M] :
    trace (A^M) = trace (D^M) ^ Fintype.card B := by
  cases M with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ M =>
    have hh := split_sum e (fun i => (A^(M+1)) i i)
      (fun _ t => (D^(M+1)) t t) (fun i => copies_pow e A D h M i i)
    simpa [trace] using hh

end
end PolymerGas.Pressure
