import PolymerGas.Duality.WeylExchange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Spectral invariance and reversal of the full operator exchange. -/
namespace PolymerGas.Duality
open Quantum Matrix ZMod
noncomputable section

variable {N : ℕ} [NeZero N] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) (p q : ℕ)

theorem operator_charpoly (A : Op N I) :
    (operatorMap e p q N A).charpoly = A.charpoly := by
  let B := fourierBasis (rowLabels e q N)
  have hc := Fintype.card_congr (rowLabels e q N)
  change (B.exchange (p+q) A).charpoly = _
  rw [BasisMap.exchange_apply, charpoly_mul_comm_of_le _ _ hc.ge,
    ← Matrix.mul_assoc, B.left, Matrix.one_mul, hc, Nat.sub_self, pow_zero, one_mul]
  split <;> simp

omit [NeZero N] [DecidableEq I] [DecidableEq J] in
theorem reverse_phase (i : I → ZMod N) (j : J → ZMod N) :
    rowLabels e.symm p N i ⬝ᵥ j =
      (if (p+q)%2 = 1 then (-1 : ZMod N) else 1) * (rowLabels e q N j ⬝ᵥ i) := by
  unfold dotProduct
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv e.symm
  intro b
  change -((-1 : ZMod N)^p) * i (e.symm b) * j b =
    _ * (-((-1 : ZMod N)^q) * j (e (e.symm b)) * i (e.symm b))
  rw [e.apply_symm_apply, index_parity p q]
  ring

omit [DecidableEq I] [DecidableEq J] in
theorem reverse_rows (N : ℕ) [NeZero N] :
    fourierRows (rowLabels e.symm p N) =
      if (p+q)%2 = 1 then (fourierRows (rowLabels e q N))ᴴ
      else (fourierRows (rowLabels e q N))ᵀ := by
  have hc : unitScale N J = unitScale N I := by
    unfold unitScale
    exact Fintype.prod_equiv e.symm _ _ (by intros; rfl)
  ext i j
  split <;> rename_i h
  · rw [conjTranspose_apply, fourierRows, fourierRows, of_apply, of_apply,
      reverse_phase e p q, if_pos h, neg_one_mul, StarMul.star_mul, phase_star,
      unitScale_star, hc, mul_comm]
  · rw [transpose_apply, fourierRows, fourierRows, of_apply, of_apply,
      reverse_phase e p q, if_neg h, one_mul, hc]

theorem operator_twice (A : Op N I) :
    operatorMap e.symm q p N (operatorMap e p q N A) = A := by
  simp only [operatorMap, BasisMap.exchange_apply, fourierBasis, reverse_rows e p q,
    Nat.add_comm q p]
  split
  · rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      rows_left, Matrix.one_mul, Matrix.mul_assoc, rows_left, Matrix.mul_one]
  · let U := fourierRows (rowLabels e q N)
    have h : Uᵀ * Uᴴᵀ = 1 := by
      rw [← transpose_mul, show Uᴴ * U = 1 from rows_left _, transpose_one]
    rw [transpose_mul, transpose_mul, transpose_transpose]
    change Uᵀ * (Uᴴᵀ * (A * Uᵀ)) * Uᴴᵀ = A
    rw [← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

end
end PolymerGas.Duality
