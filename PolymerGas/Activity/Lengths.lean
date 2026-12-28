import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

namespace PolymerGas.Activity

theorem length_bounds (M m k : ℕ) (hm : 0 < m) (hM : m ≤ M)
    (hk : k = M / m ∨ (0 < M % m ∧ k = M / m + 1)) :
    M ≤ 2 * m * k ∧ (m + 1) * k ≤ 2 * M := by
  have hdiv : 0 < M / m := Nat.div_pos hM hm
  have hmod : M % m < m := Nat.mod_lt M hm
  have hdecomp : M % m + m * (M / m) = M := Nat.mod_add_div M m
  have hm1 : 1 ≤ m := by omega
  have hq1 : 1 ≤ M / m := by omega
  have hmq : M / m ≤ m * (M / m) := by nlinarith [Nat.mul_le_mul_right (M / m) hm1]
  have hmqM : m * (M / m) ≤ M := by omega
  rcases hk with hk | ⟨hrem, hk⟩
  · rw [hk]
    constructor
    · have hmqLower : m ≤ m * (M / m) := by nlinarith [Nat.mul_le_mul_left m hq1]
      nlinarith [hdecomp]
    · calc
        (m + 1) * (M / m) = m * (M / m) + M / m := by simp [Nat.add_mul]
        _ ≤ m * (M / m) + m * (M / m) := Nat.add_le_add_left hmq _
        _ ≤ 2 * M := by nlinarith [hmqM]
  · rw [hk]
    have hr1 : 1 ≤ M % m := by omega
    constructor <;> nlinarith [hdecomp, hmqM]

end PolymerGas.Activity
