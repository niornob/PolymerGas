import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Shift and clock operators in the configuration basis. -/

namespace PolymerGas.Quantum
open Matrix ZMod AddChar
noncomputable section

abbrev Op (N : ℕ) (ι : Type) := Matrix (ι → ZMod N) (ι → ZMod N) ℂ

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] [DecidableEq ι]

def shift (a : ι → ZMod N) : Op N ι :=
  Matrix.of fun r c => if r = c + a then 1 else 0

def clock (b : ι → ZMod N) : Op N ι :=
  diagonal fun c => stdAddChar (c ⬝ᵥ b)

theorem shift_basis (a c : ι → ZMod N) :
    shift a *ᵥ Pi.single c 1 = Pi.single (c + a) 1 := by
  rw [mulVec_single_one]
  funext r
  simp [shift, Matrix.col, Pi.single_apply]

theorem clock_basis (b c : ι → ZMod N) :
    clock b *ᵥ Pi.single c 1 = stdAddChar (c ⬝ᵥ b) • (Pi.single c 1 : (ι → ZMod N) → ℂ) := by
  rw [clock, diagonal_mulVec_single]
  funext r
  by_cases h : r = c
  · subst r
    simp
  · simp [h]

omit [NeZero N] [DecidableEq ι] in
@[simp] theorem shift_zero : shift (0 : ι → ZMod N) = 1 := by
  ext i j
  simp [shift, Matrix.one_apply]

omit [DecidableEq ι] in
@[simp] theorem clock_zero : clock (0 : ι → ZMod N) = 1 := by
  simp [clock]

theorem shift_add (a b : ι → ZMod N) : shift (a + b) = shift a * shift b := by
  ext i j
  rw [Matrix.mul_apply]
  simp [shift, mul_ite, add_assoc, add_comm b a]

theorem clock_add (a b : ι → ZMod N) : clock (a + b) = clock a * clock b := by
  unfold clock
  rw [diagonal_mul_diagonal]
  congr 1
  funext j
  simp only [dotProduct_add, map_add_eq_mul]

/-- In this order the shift contributes the negative phase. -/
theorem shift_clock (a b : ι → ZMod N) :
    shift a * clock b = stdAddChar (-(a ⬝ᵥ b)) • (clock b * shift a) := by
  ext i j
  unfold clock
  rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  by_cases h : i = j + a
  · subst i
    simp only [shift, of_apply, if_true, one_mul, mul_one, ← map_add_eq_mul, add_dotProduct]
    rw [add_comm (j ⬝ᵥ b), neg_add_cancel_left]
  · simp [shift, h]

theorem shift_clock_commute (a b : ι → ZMod N) (h : a ⬝ᵥ b = 0) :
    shift a * clock b = clock b * shift a := by
  rw [shift_clock, h, neg_zero, map_zero_eq_one, one_smul]

end
end PolymerGas.Quantum
