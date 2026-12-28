import PolymerGas.Cubical.Segment

namespace PolymerGas.Cubical

def centered {L : ℕ} (a : ZMod L) (n : ℕ) (h : 2*n+2 < L) : Segment L :=
  ⟨a - n, 2*n+2, h⟩

theorem centered_edge {L : ℕ} [NeZero L] (a : ZMod L) (n : ℕ) (h : 2*n+2 < L)
    (t : ℤ) (lo : -(n : ℤ) ≤ t) (hi : t ≤ n) :
    (centered a n h).edge (a + (t : ZMod L)) := by
  have hb : (t + n).toNat ≤ 2*n := by omega
  have hm : (t + n).toNat < L := by omega
  have he : (((t+n).toNat : ℕ) : ZMod L) = (t : ZMod L) + n := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ t + n),
      Int.cast_add, Int.cast_natCast]
  change ((a + (t : ZMod L)) - (a - n)).val < 2*n+2
  rw [show a + (t : ZMod L) = a - n + ((t+n).toNat : ZMod L) by rw [he]; abel,
    offset_cast _ _ hm]
  omega

end PolymerGas.Cubical
