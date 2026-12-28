import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-! Matrix ranks under signed transposition, including empty row and column types. -/
namespace PolymerGas.Percolation
open Matrix
open scoped Classical

variable {K I J U V : Type} [Field K] [Fintype I] [Fintype J] [Fintype U] [Fintype V]

theorem rank_scaled_le (A B : Matrix I J K) (a : I → K) (b : J → K)
    (h : ∀ i j, A i j = a i * b j * B i j) : A.rank ≤ B.rank := by
  have he : A = diagonal a * B * diagonal b := by
    ext i j
    rw [h, mul_diagonal, diagonal_mul]
    ring
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_signed_transpose (A : Matrix I J K) (B : Matrix V U K)
    (e : I ≃ U) (f : J ≃ V) (a : I → K) (b : J → K)
    (ha : ∀ i, a i * a i = 1) (hb : ∀ j, b j * b j = 1)
    (h : ∀ i j, A i j = a i * b j * B (f j) (e i)) : A.rank = B.rank := by
  let C := Bᵀ.submatrix e f
  have hc : C.rank = B.rank := (rank_submatrix _ e f).trans (rank_transpose B)
  rw [← hc]
  apply le_antisymm (rank_scaled_le A C a b h)
  apply rank_scaled_le C A a b
  intro i j
  rw [h]
  change B (f j) (e i) = _
  rw [← mul_assoc, mul_mul_mul_comm (a i) (b j), ha, hb, one_mul, one_mul]

end PolymerGas.Percolation
