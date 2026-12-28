import Mathlib.Data.Nat.Basic

namespace PolymerGas.Pressure

theorem axis_exact {l : ℕ} (hl : 2 ≤ l) (L : ℕ) :
    L - L / l * (l - 2) = 2 * (L / l) + L % l := by
  have hdecomp : L / l * l + L % l = L := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod L l)
  have hsub : l - 2 + 2 = l := Nat.sub_add_cancel hl
  have hfactor : L / l * l = L / l * (l - 2) + 2 * (L / l) := by
    rw [Nat.mul_comm 2, ← Nat.mul_add,hsub]
  omega

theorem axis_loss {l : ℕ} (hl : 2 ≤ l) (L : ℕ) :
    L - L / l * (l - 2) ≤ 2 * (L / l) + l := by
  rw [axis_exact hl]
  exact Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt L (by omega : 0 < l))) _

end PolymerGas.Pressure
