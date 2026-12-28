import PolymerGas.Trace.Cyclic

namespace PolymerGas.Trace
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

theorem cut_path_power (U T : Matrix I I ℂ) (n : ℕ) (r t : I) :
    (U * T ^ n) r t = ∑ q : Fin n → I, ∏ i : Fin (n+1),
      (if i = 0 then U else T)
        (Fin.cons (α := fun _ => I) r q i) (Fin.snoc (α := fun _ => I) q t i) := by
  cases n with
  | zero =>
      simp [Fin.snoc]
  | succ n =>
      rw [Matrix.mul_apply]
      conv_rhs => rw [split_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [path_power, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      conv_rhs => rw [Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
      simp [Fin.cons_zero, Fin.cons_succ]

/-- The factor on the first edge may differ from every subsequent factor. -/
theorem cyclic_cut (U T : Matrix I I ℂ) (M : ℕ) [NeZero M] :
    Matrix.trace (U * T ^ (M-1)) =
      ∑ s : ZMod M → I, ∏ i : ZMod M, (if i = 0 then U else T) (s i) (s (i+1)) := by
  cases M with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change (∑ r, (U * T ^ n) r r) =
      ∑ s : Fin (n+1) → I, ∏ i : Fin (n+1), (if i = 0 then U else T) (s i) (s (i+1))
    rw [split_sum]
    simp_rw [cut_path_power, Fin.snoc_eq_cons_rotate, finRotate_succ_apply]

end PolymerGas.Trace
