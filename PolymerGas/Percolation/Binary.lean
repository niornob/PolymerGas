import PolymerGas.Percolation.Cube
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PolymerGas.Percolation

def binaryCode {r : ℕ} (x : Fin r → Bool) : ℕ :=
  ∑ i : Fin r, if x i then 2 ^ i.val else 0

theorem binaryCode_bitFlip_le {r : ℕ} (j : Fin r) (x : Fin r → Bool) :
    binaryCode (bitFlip j x) ≤ binaryCode x + 2 ^ j.val := by
  have hsum : ∑ i : Fin r, (if i = j then 2 ^ i.val else 0) = 2 ^ j.val := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hij
      simp [hij]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  unfold binaryCode
  calc
    (∑ i : Fin r, if (bitFlip j x) i then 2 ^ i.val else 0) ≤
        ∑ i : Fin r, ((if x i then 2 ^ i.val else 0) +
          (if i = j then 2 ^ i.val else 0)) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hij : i = j
      · subst i
        cases hx : x j <;> simp [bitFlip, hx]
      · simp [bitFlip, hij]
    _ = (∑ i : Fin r, if x i then 2 ^ i.val else 0) + 2 ^ j.val := by
      rw [Finset.sum_add_distrib, hsum]

theorem binaryCode_le_bitFlip_add {r : ℕ} (j : Fin r) (x : Fin r → Bool) :
    binaryCode x ≤ binaryCode (bitFlip j x) + 2 ^ j.val := by
  have h := binaryCode_bitFlip_le (r := r) j (bitFlip j x)
  have hinv : bitFlip j (bitFlip j x) = x := (bitFlip j).left_inv x
  simpa [hinv] using h

end PolymerGas.Percolation
