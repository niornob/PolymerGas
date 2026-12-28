import PolymerGas.Thermal.LayerLower
import PolymerGas.Thermal.OutsideTrace

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Unitary
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B Q W : Matrix I I ℂ}

omit [DecidableEq I] in
theorem compressed_eq (hQ : Qᴴ = Q) (hi : Q*Q = Q) (hc : Commute A Q) :
    Q * A * Qᴴ = Q * A := by
  rw [hQ,Matrix.mul_assoc,hc.eq,← Matrix.mul_assoc,hi]

omit [DecidableEq I] in
theorem compressed_psd (h : A.PosSemidef) (hQ : Qᴴ = Q)
    (hi : Q*Q = Q) (hc : Commute A Q) : (Q*A).PosSemidef := by
  rw [← compressed_eq hQ hi hc]
  exact h.mul_mul_conjTranspose_same Q

theorem compressed_le (h : A.PosSemidef) (hQ : Qᴴ = Q)
    (hi : Q*Q = Q) (hc : Commute A Q) : Q*A ≤ A := by
  have ht := h.mul_mul_conjTranspose_same (1-Q)
  rw [conjTranspose_sub,conjTranspose_one,hQ,sub_mul,one_mul,mul_sub,mul_one,
    sub_mul,hc.eq,Matrix.mul_assoc Q A Q,hc.eq,← Matrix.mul_assoc,hi,sub_self,sub_zero] at ht
  exact Matrix.le_iff.mpr ht

theorem compressed_pow (hi : Q*Q = Q) (hc : Commute A Q) (m : ℕ) [NeZero m] :
    (Q*A)^m = Q * A^m := by
  have hh (n : ℕ) : Q^(n+1) = Q := by
    induction n with
    | zero => rw [pow_one]
    | succ n ih => rw [pow_succ,ih,hi]
  rw [hc.symm.mul_pow,show Q^m = Q from by simpa [Nat.sub_add_cancel (NeZero.pos m)] using hh (m-1)]

omit [DecidableEq I] in
theorem pin_commutes {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (e : I ≃ J × K) (v : J → ℂ) (T : Matrix K K ℂ) :
    Commute (outsideLift e T) (localPin e v) := by
  show _ * _ = _ * _
  rw [outsideLift,localPin,submatrix_mul_equiv,submatrix_mul_equiv,
    ← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul,mul_one,mul_one]

end
end PolymerGas.Thermal
