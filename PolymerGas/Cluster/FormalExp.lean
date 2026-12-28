import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A formal differential equation determines the coefficients of the exponential.
Only finite sums enter the argument. -/

namespace PolymerGas.Cluster
open PowerSeries
noncomputable section

variable {R : Type} [Field R] [CharZero R]

def expPart (L : PowerSeries R) (m : ℕ) :=
  ∑ j ∈ Finset.range (m+1), (j.factorial : R)⁻¹ • L ^ j

omit [CharZero R] in
theorem expPart_const (L : PowerSeries R) (hL : constantCoeff L = 0) (m : ℕ) :
    constantCoeff (expPart L m) = 1 := by
  rw [expPart, Finset.sum_range_succ', map_add, map_sum]
  simp [constantCoeff_smul, hL]

theorem expPart_derivative (L : PowerSeries R) (m : ℕ) :
    derivative R (expPart L (m+1)) = derivative R L * expPart L m := by
  rw [expPart, Finset.sum_range_succ', map_add, map_sum, expPart, Finset.mul_sum]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    Derivation.map_one_eq_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.map_smul, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, ← Nat.cast_smul_eq_nsmul R,
    smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_smul_comm]
  rw [mul_comm (derivative R L)]
  congr 1
  have hj : ((j+1 : ℕ) : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hj, mul_one]

theorem formal_exp_coeff (Z L : PowerSeries R) (hz : constantCoeff Z = 1)
    (hl : constantCoeff L = 0) (hd : derivative R Z = derivative R L * Z)
    (n m : ℕ) (h : n ≤ m) : coeff n Z = coeff n (expPart L m) := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        hz, expPart_const L hl]
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        have hn : (n : R) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        apply mul_right_cancel₀ hn
        rw [← coeff_derivative, ← coeff_derivative, hd, expPart_derivative,
          coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega) m (by omega)]

end
end PolymerGas.Cluster
