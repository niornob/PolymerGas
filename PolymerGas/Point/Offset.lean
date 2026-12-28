import PolymerGas.Point.RootCount

namespace PolymerGas.Point
open scoped Classical

def offset (x y : ℤ) : Fin 5 :=
  ⟨(y - x + 2).toNat % 5, Nat.mod_lt _ (by decide)⟩

theorem offset_injective {x y z : ℤ} (hy : x - 2 ≤ y ∧ y ≤ x + 2)
    (hz : x - 2 ≤ z ∧ z ≤ x + 2)
    (h : offset x y = offset x z) : y = z := by
  have hy0 : 0 ≤ y - x + 2 := by omega
  have hy4 : y - x + 2 ≤ 4 := by omega
  have hz0 : 0 ≤ z - x + 2 := by omega
  have hz4 : z - x + 2 ≤ 4 := by omega
  have hv := congrArg Fin.val h
  simp only [offset] at hv
  have hyt : ((y - x + 2).toNat : ℤ) = y - x + 2 := Int.toNat_of_nonneg hy0
  have hzt : ((z - x + 2).toNat : ℤ) = z - x + 2 := Int.toNat_of_nonneg hz0
  omega

end PolymerGas.Point
