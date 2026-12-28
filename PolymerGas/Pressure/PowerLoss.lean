import Mathlib.Tactic.Ring

namespace PolymerGas.Pressure

theorem power_loss {a L : ℕ} (h : a ≤ L) (d : ℕ) :
    L^d - a^d ≤ d * (L-a) * L^(d-1) := by
  cases d with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,Nat.sub_le_iff_le_add]
    induction n with
    | zero => simp [Nat.sub_add_cancel h]
    | succ n ih =>
      have he : a^(n+1)*L = a^(n+1)*(L-a) + a^(n+2) := by
        rw [pow_succ a (n+1),← Nat.mul_add,Nat.sub_add_cancel h]
      calc
        L^(n+2) = L^(n+1)*L := pow_succ _ _
        _ ≤ ((n+1)*(L-a)*L^n + a^(n+1))*L := Nat.mul_le_mul_right L ih
        _ = (n+1)*(L-a)*L^n*L + (a^(n+1)*(L-a) + a^(n+2)) := by rw [Nat.add_mul,he]
        _ ≤ (n+1)*(L-a)*L^n*L + (L^(n+1)*(L-a) + a^(n+2)) :=
          Nat.add_le_add_left (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)) _) _
        _ = _ := by ring

end PolymerGas.Pressure
