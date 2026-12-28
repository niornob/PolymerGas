import PolymerGas.Cubical.Slicing
import PolymerGas.Cubical.Arc

/-! Integrate the vertical part from the slice at zero. -/

namespace PolymerGas.Cubical

variable {d L : ℕ} [NeZero L] {R : Type} [CommRing R]

def primitive (f : Cube (d+1) L → R) (n : ZMod L) (c : Cube d L) : R :=
  (-1 : R)^c.2.card * arc (fun i => slab f i c) n

theorem primitive_diff (f : Cube (d+1) L → R) (hf : ∀ c, diff f c = 0)
    (n : ZMod L) (c : Cube d L) :
    diff (primitive f n) c = slice f n c - slice f 0 c := by
  unfold primitive
  rw [diff_parity]
  unfold arc
  rw [diff_sum]
  simp_rw [slab_diff f hf]
  rw [← Finset.mul_sum, ← mul_assoc, neg_mul_neg, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  exact arc_diff (fun i => slice f i c) n

theorem primitive_step (f : Cube (d+1) L → R) (n : ZMod L) (c : Cube d L) :
    (-1 : R)^c.2.card * (primitive f (n+1) c - primitive f n c) =
      slab f n c - if n = -1 then slabSum f c else 0 := by
  unfold primitive
  rw [← mul_sub, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, arc_step]
  rfl

end PolymerGas.Cubical
