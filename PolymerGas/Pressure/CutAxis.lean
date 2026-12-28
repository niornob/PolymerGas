import PolymerGas.Cubical.Cells

/-! A coordinate in a full interval and the same interval with a margin on both sides.
A margin of zero keeps the entire interval, and one keeps the interior. -/

namespace PolymerGas.Pressure
open Cubical
open scoped Classical
noncomputable section

variable {L l a : ℕ}

def axisMap (L l a : ℕ) (u : Fin (L/l) × Fin (l-2*a)) : ZMod L :=
  ↑(u.1.val*l + (a + u.2.val))

theorem axis_end (k : Fin (L/l)) : (k.val+1)*l ≤ L :=
  (Nat.mul_le_mul_right l k.isLt).trans (Nat.div_mul_le_self L l)

theorem axis_val (u : Fin (L/l) × Fin (l-2*a)) :
    (axisMap L l a u).val = u.1.val*l + (a + u.2.val) := by
  apply ZMod.val_natCast_of_lt
  refine lt_of_lt_of_le ?_ (axis_end u.1)
  rw [Nat.add_mul,one_mul]
  have := u.2.isLt
  omega

theorem axis_div (u : Fin (L/l) × Fin (l-2*a)) :
    (axisMap L l a u).val / l = u.1.val := by
  have := u.2.isLt
  rw [axis_val,Nat.mul_comm, Nat.mul_add_div (by omega : 0 < l),
    Nat.div_eq_of_lt (by omega : a + u.2.val < l),Nat.add_zero]

theorem axis_injective (L l a : ℕ) : Function.Injective (axisMap L l a) := by
  intro u v h
  have he := congrArg (fun x : ZMod L => x.val / l) h
  have hh := congrArg ZMod.val h
  dsimp only at he
  rw [axis_div,axis_div] at he
  rw [axis_val,axis_val,he] at hh
  exact Prod.ext (Fin.ext he) (Fin.ext (by omega))

end
end PolymerGas.Pressure
