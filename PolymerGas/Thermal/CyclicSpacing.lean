import PolymerGas.Thermal.Transverse

namespace PolymerGas.Thermal
open Cubical Activity
open scoped Classical
noncomputable section

variable {L r b : ℕ}

/-- Leave the same gap across the seam as between successive centers. -/
theorem cyclic_gap {x y : ℕ} (hxy : x + 2*r + 1 ≤ y) (hy : y + 2*r + 1 ≤ L) :
    ¬ Span (r+r) (x : ZMod L) (y : ZMod L) := by
  rintro ⟨k,hl,hu,hk⟩
  have hd : (L:ℤ) ∣ (y:ℤ) - (x+k) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_natCast,sub_eq_zero]
    exact hk
  have hh := Int.le_of_dvd (by omega : 0 < (y:ℤ) - (x+k)) hd
  omega

def center (L r : ℕ) (i : Fin b) : ZMod L := ↑(i.val * (2*r+1))

theorem centers_separated (h : b*(2*r+1) ≤ L) {i j : Fin b} (hne : i ≠ j) :
    ¬ Span (r+r) (center L r i) (center L r j) := by
  have hg (a c : Fin b) (hac : a < c) :
      ¬ Span (r+r) (center L r a) (center L r c) := by
    have hh := Nat.mul_le_mul_right (2*r+1) (show a.val+1 ≤ c.val from hac)
    have hh' := (Nat.mul_le_mul_right (2*r+1) (show c.val+1 ≤ b from c.isLt)).trans h
    rw [Nat.add_mul,one_mul] at hh hh'
    exact cyclic_gap (by omega) (by omega)
  rcases lt_or_gt_of_ne hne with hi | hi
  · exact hg _ _ hi
  · exact fun he => hg _ _ hi he.symm

end
end PolymerGas.Thermal
