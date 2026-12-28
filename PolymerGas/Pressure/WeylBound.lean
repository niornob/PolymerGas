import PolymerGas.Pressure.TraceComparison
import PolymerGas.Duality.Hermitian

/-! The operator norm here is the Hilbert space operator norm. -/

namespace PolymerGas.Pressure
open Matrix Quantum Duality
open scoped Classical Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι]

theorem shift_norm (a : ι → ZMod N) : ‖shift a‖ = 1 := by
  have hh : Star.star (shift a) = shift (-a) := by
    change (shift a)ᴴ = _
    ext i j
    simp [shift,← sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm]
  have hn := CStarRing.norm_star_mul_self (x := shift a)
  rw [hh,← shift_add,neg_add_cancel,shift_zero,norm_one] at hn
  nlinarith [norm_nonneg (shift a)]

theorem clock_norm (a : ι → ZMod N) : ‖clock a‖ = 1 := by
  have hh : Star.star (clock a) = clock (-a) := by
    change (clock a)ᴴ = _
    rw [clock,diagonal_conjTranspose,clock]
    congr 1
    funext j
    rw [dotProduct_neg]
    exact phase_star _
  have hn := CStarRing.norm_star_mul_self (x := clock a)
  rw [hh,← clock_add,neg_add_cancel,clock_zero,norm_one] at hn
  nlinarith [norm_nonneg (clock a)]

theorem average_norm (N : ℕ) [NeZero N] [Nonempty ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (ha : ‖A‖ ≤ 1) :
    ‖average N A‖ ≤ 1 := by
  have hh (n : ZMod N) : ‖A^n.val‖ ≤ 1 :=
    (norm_pow_le A _).trans (pow_le_one₀ (norm_nonneg A) ha)
  rw [average,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by exact_mod_cast NeZero.pos N : (0:ℝ) < N),mul_one]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ => hh n)).trans ?_)
  simp [ZMod.card]

end
end PolymerGas.Pressure
