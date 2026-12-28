import PolymerGas.Cubical.Arc

namespace PolymerGas.Cubical

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem offset_cast (a : ZMod L) (n : ℕ) (hn : n < L) :
    ((a + (n : ZMod L)) - a).val = n := by
  have hcancel : a + (n : ZMod L) - a = (n : ZMod L) := by abel
  rw [hcancel, ZMod.val_natCast_of_lt hn]

theorem offset_succ (a x : ZMod L) (h : (x-a).val+1 < L) :
    (x+1-a).val = (x-a).val+1 := by
  have hshift : x + 1 - a = (x-a) + 1 := by abel
  have hrepr : (x-a) + 1 = (((x-a).val+1 : ℕ) : ZMod L) := by
    rw [Nat.cast_add_one, ZMod.natCast_zmod_val]
  rw [hshift, hrepr]
  exact ZMod.val_natCast_of_lt h

theorem offset_end (a x : ZMod L) :
    a + ((x-a).val : ZMod L) = x := by
  rw [ZMod.natCast_zmod_val]
  abel

end PolymerGas.Cubical
