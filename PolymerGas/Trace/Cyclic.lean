import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.ZMod.Basic

/-! A cyclic sum over configurations, with the time direction fixed by matrix order. -/

namespace PolymerGas.Trace
open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem split_sum (n : ℕ) (f : (Fin (n+1) → I) → ℂ) :
    ∑ s, f s = ∑ a : I, ∑ q : Fin n → I, f (Fin.cons a q) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem path_power (T : Matrix I I ℂ) (n : ℕ) (r t : I) :
    (T ^ (n+1)) r t = ∑ q : Fin n → I, ∏ i : Fin (n+1),
      T (Fin.cons (α := fun _ => I) r q i) (Fin.snoc (α := fun _ => I) q t i) := by
  induction n generalizing r with
  | zero =>
    simp [Fin.snoc]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, split_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    conv_rhs => rw [Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- Row at i, column at i+1, including the seam and the one-slice case. -/
theorem cyclic_power (T : Matrix I I ℂ) (M : ℕ) [NeZero M] :
    Matrix.trace (T ^ M) =
      ∑ s : ZMod M → I, ∏ i : ZMod M, T (s i) (s (i + 1)) := by
  cases M with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change (∑ r, (T ^ (n+1)) r r) =
      ∑ s : Fin (n+1) → I, ∏ i : Fin (n+1), T (s i) (s (i + 1))
    rw [split_sum]
    simp_rw [path_power, Fin.snoc_eq_cons_rotate, finRotate_succ_apply]

end PolymerGas.Trace
