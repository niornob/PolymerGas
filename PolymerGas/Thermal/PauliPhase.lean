import PolymerGas.Thermal.SectorShift

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Duality Quantum ZMod
variable {N : ℕ} [NeZero N] {I : Type} [Fintype I]

omit [NeZero N] in
theorem shift_adjoint (a : I → ZMod N) : (shift a)ᴴ = shift (-a) := by
  ext i j
  simp [shift,← sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm]

theorem clock_adjoint (a : I → ZMod N) : (clock a)ᴴ = clock (-a) := by
  rw [clock,diagonal_conjTranspose,clock]
  congr 1
  funext j
  rw [dotProduct_neg]
  exact phase_star _

variable (X : Cellular (ZMod N)) (p : ℕ) (d e : X.Col (p+1))

theorem repair_unitary :
    (pauliRepair X p d e)ᴴ * pauliRepair X p d e = 1 ∧
      pauliRepair X p d e * (pauliRepair X p d e)ᴴ = 1 := by
  rw [pauliRepair,conjTranspose_mul,clock_adjoint,shift_adjoint,neg_neg]
  constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (clock (-d)),← clock_add,neg_add_cancel,
      clock_zero,one_mul,← shift_add,add_neg_cancel,shift_zero]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (shift (-e)),← shift_add,neg_add_cancel,
      shift_zero,one_mul,← clock_add,add_neg_cancel,clock_zero]

theorem repair_clock_phase (v : X.Col (p+1)) :
    (pauliRepair X p d e)ᴴ * clock v * pauliRepair X p d e =
      stdAddChar (-(e ⬝ᵥ v)) • clock v := by
  rw [pauliRepair,conjTranspose_mul,clock_adjoint,shift_adjoint,neg_neg,
    Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (clock v),← clock_add,
    ← Matrix.mul_assoc (clock (-d)),← clock_add,add_comm v d,neg_add_cancel_left,
    ← Matrix.mul_assoc,shift_clock,smul_mul_assoc,Matrix.mul_assoc,← shift_add,
    add_neg_cancel,shift_zero,mul_one]

theorem repair_shift_phase (u : X.Col (p+1)) :
    (pauliRepair X p d e)ᴴ * shift u * pauliRepair X p d e =
      stdAddChar (-(u ⬝ᵥ d)) • shift u := by
  have he : shift u * pauliRepair X p d e =
      stdAddChar (-(u ⬝ᵥ d)) • (pauliRepair X p d e * shift u) := by
    rw [pauliRepair,← Matrix.mul_assoc,shift_clock,smul_mul_assoc,Matrix.mul_assoc,
      Matrix.mul_assoc,← shift_add,← shift_add,add_comm u]
  rw [Matrix.mul_assoc,he,mul_smul_comm,← Matrix.mul_assoc,(repair_unitary X p d e).1,
    one_mul]

end
end PolymerGas.Thermal
