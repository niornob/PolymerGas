import PolymerGas.Thermal.CyclicProjector

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality ZMod AddChar
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {U V : Matrix I I ℂ}

theorem average_adjoint (hu : U ^ N = 1) (hi : Uᴴ * U = 1) :
    (average N U)ᴴ = average N U := by
  have hh : Uᴴ * average N U = average N U := by
    calc
      _ = Uᴴ * (U * average N U) := by rw [mul_average U hu]
      _ = _ := by rw [← Matrix.mul_assoc,hi,one_mul]
  have he := congrArg Matrix.conjTranspose hh
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at he
  have hp (n : ℕ) : (average N U)ᴴ * U^n = (average N U)ᴴ := by
    induction n with
    | zero => rw [pow_zero,mul_one]
    | succ n ih => rw [pow_succ,← Matrix.mul_assoc,ih,he]
  have ha : (average N U)ᴴ * average N U = (average N U)ᴴ := by
    conv_lhs => rhs; unfold average
    rw [mul_smul_comm,Finset.mul_sum]
    simp only [hp,Finset.sum_const,Finset.card_univ,ZMod.card,← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul,inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N : (N:ℂ) ≠ 0),one_smul]
  have hb := congrArg Matrix.conjTranspose ha
  rw [conjTranspose_mul,conjTranspose_conjTranspose,ha] at hb
  exact hb

theorem spectral_adjoint (hu : U ^ N = 1) (hi : Uᴴ * U = 1) (j : ZMod N) :
    (spectral U j)ᴴ = spectral U j := by
  rw [spectral_average]
  apply average_adjoint (scaled_period hu _)
  rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,smul_smul,phase_star,
    ← map_add_eq_mul,neg_add_cancel,map_zero_eq_one,one_smul,hi]

end
end PolymerGas.Thermal
