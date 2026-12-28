import PolymerGas.Gauge.GridPair
import PolymerGas.Duality.Trotter

/-! Match complementary field degrees with the physically graded dual cubical lattice. -/

namespace PolymerGas.Point
open Quantum Duality Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
local notation "R" => ZMod N
local notation "X" => torus R D L
local notation "Y" => dualGrid R D L

def gridPair (N D L : ℕ) [NeZero L] (p s : ℕ) (hd : p+1+(s+1) = D) :
    SpatialPair (torus (ZMod N) D L) (dualGrid (ZMod N) D L) p s where
  lower := Gauge.across N D L _ _ (by omega)
  middle := Gauge.across N D L _ _ (by omega)
  upper := Gauge.across N D L _ _ (by omega)
  lower_inc := Gauge.across_inc _ _ (by omega)
  upper_inc := Gauge.across_inc _ _ (by omega)

def gridPull {A : Type} (p : ℤ) (u : (Y).cell p → A) (b : (X).cell p) :=
  u (gridCell R D L p b)

end
end PolymerGas.Point
