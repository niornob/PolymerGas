import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic

/-! A complex-linear change of basis, preceded in even spatial
dimension by ordinary transpose in the configuration basis. -/
namespace PolymerGas.Duality
open Matrix
noncomputable section

structure BasisMap (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] where
  U : Matrix J I ℂ
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1

namespace BasisMap
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (B : BasisMap I J) (d : ℕ)

def exchange : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ where
  toFun A := B.U * (if d % 2 = 1 then A else Aᵀ) * B.Uᴴ
  map_add' A C := by split <;> simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by split <;> simp [Matrix.mul_smul, Matrix.smul_mul]

theorem exchange_apply (A : Matrix I I ℂ) :
    B.exchange d A = B.U * (if d % 2 = 1 then A else Aᵀ) * B.Uᴴ := rfl

theorem exchange_one : B.exchange d 1 = 1 := by
  simp [exchange_apply, B.right]

theorem exchange_mul (A C : Matrix I I ℂ) :
    B.exchange d (A * C) = if d % 2 = 1 then B.exchange d A * B.exchange d C
      else B.exchange d C * B.exchange d A := by
  have he (V W : Matrix I I ℂ) :
      B.U * V * B.Uᴴ * (B.U * W * B.Uᴴ) = B.U * (V * W) * B.Uᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ B.Uᴴ B.U, B.left,
      Matrix.mul_one, Matrix.mul_assoc B.U V W]
  by_cases hd : d % 2 = 1 <;> simp [exchange_apply, hd, he]

theorem exchange_pow (A : Matrix I I ℂ) (n : ℕ) :
    B.exchange d (A ^ n) = B.exchange d A ^ n := by
  induction n with
  | zero => simp [exchange_one]
  | succ n ih =>
    rw [pow_succ, exchange_mul, ih]
    split
    · exact (pow_succ _ _).symm
    · exact (pow_succ' _ _).symm

theorem exchange_trace (A : Matrix I I ℂ) :
    trace (B.exchange d A) = trace A := by
  rw [exchange_apply, trace_mul_comm, ← Matrix.mul_assoc, B.left, Matrix.one_mul]
  split <;> simp

theorem trace_pair (A C : Matrix I I ℂ) :
    trace (B.exchange d A * B.exchange d C) = trace (A * C) := by
  rw [← B.exchange_trace d (A * C), exchange_mul]
  split
  · rfl
  · exact trace_mul_comm _ _

theorem exchange_adjoint (A : Matrix I I ℂ) :
    B.exchange d Aᴴ = (B.exchange d A)ᴴ := by
  by_cases h : d % 2 = 1 <;> simp [exchange_apply, h, Matrix.mul_assoc]
  rfl

theorem exchange_bijective : Function.Bijective (B.exchange d) := by
  have hl (A : Matrix I I ℂ) :
      B.Uᴴ * B.exchange d A * B.U = if d % 2 = 1 then A else Aᵀ := by
    rw [exchange_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, B.left,
      Matrix.one_mul, Matrix.mul_assoc, B.left, Matrix.mul_one]
  constructor
  · intro A C he
    have e := (hl A).symm.trans ((congrArg (fun V => B.Uᴴ * V * B.U) he).trans (hl C))
    split at e
    · exact e
    · exact Matrix.transpose_injective e
  · intro C
    let V := B.Uᴴ * C * B.U
    refine ⟨if d % 2 = 1 then V else Vᵀ, ?_⟩
    rw [exchange_apply, show (if d % 2 = 1 then (if d % 2 = 1 then V else Vᵀ)
      else (if d % 2 = 1 then V else Vᵀ)ᵀ) = V by split <;> simp_all]
    unfold V
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, B.right,
      Matrix.one_mul, Matrix.mul_assoc, B.right, Matrix.mul_one]

end BasisMap
end
end PolymerGas.Duality
