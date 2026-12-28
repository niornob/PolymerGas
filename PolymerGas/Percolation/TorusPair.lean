import PolymerGas.Percolation.MiddlePair
import PolymerGas.Gauge.GridPair

/-! Transport the complementary plaquettes back to the original grid.
Use the inverse permutation on the return trip. -/
namespace PolymerGas.Gauge
open Cubical
noncomputable section

variable {N d L : ℕ} [NeZero L]
local notation "R" => ZMod N
local notation "X" => torus R d L

def acrossCell (N d L : ℕ) [NeZero L] (i k : ℤ) (h : k = d-i) :
    (torus (ZMod N) d L).cell i ≃ (torus (ZMod N) d L).cell k :=
  (across N d L i k h).trans (gridCell (ZMod N) d L k).symm

theorem acrossCell_inc (i k : ℤ) (h : k+1 = d-i)
    (a : (X).cell i) (b : (X).cell (i+1)) :
    (X).bd i a b =
      dualEntry R (acrossCell N d L (i+1) k (by omega) b).val
        (acrossCell N d L i (k+1) h a).val := by
  rw [across_inc i k h, ← grid_entry R k]
  rfl


variable (N L p : ℕ) [NeZero L]
local notation "D" => 2*(p+2)
local notation "T" => torus (ZMod N) D L
local notation "M" => acrossCell N D L (p+1+1) (p+1+1) (by omega)
local notation "A" => acrossCell N D L (p+1+1+1) (p+1) (by omega)
local notation "B" => acrossCell N D L (p+1) (p+1+1+1) (by omega)

def torusPair : MiddlePair T p where
  mid := M
  outer := A
  a c := orientation (ZMod N) ((M) c).val.2
  b c := orientation (ZMod N) ((A) c).val.2
  aa _ := orientation_square _ _
  bb _ := orientation_square _ _
  inc i j := by
    rw [acrossCell_inc (p+1+1) (p+1) (by omega), dualEntry, mul_comm
      (orientation (ZMod N) ((A) j).val.2)]
    rfl

def torusReturn : MiddlePair T p where
  mid := (M).symm
  outer := (B).symm
  a c := orientation (ZMod N) c.val.2
  b c := orientation (ZMod N) c.val.2
  aa _ := orientation_square _ _
  bb _ := orientation_square _ _
  inc i j := by
    have h := acrossCell_inc (N := N) (d := D) (L := L)
      (p+1) (p+1+1) (by omega) ((B).symm j) ((M).symm i)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, dualEntry] at h
    rw [h, ← mul_assoc, mul_mul_mul_comm (orientation (ZMod N) i.val.2),
      orientation_square, orientation_square, one_mul, one_mul]
    rfl

theorem torusPair_inverse : (torusReturn N L p).star = (torusPair N L p).star.symm := rfl

end
end PolymerGas.Gauge
