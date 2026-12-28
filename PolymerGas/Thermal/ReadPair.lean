import PolymerGas.Thermal.SpatialWinding
import PolymerGas.Point.GridPair

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {N D L k : ℕ} [NeZero L]
    {p : ℤ}
local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

open Duality

theorem matching_across (i j : ℤ) (h : i = D-j) :
    matching (dual (ZMod N) D L) D i j h =
      Gauge.across N D L i j (by omega) := by
  have ha (m n : ℤ) (he : n = D-m) (a : Cell D L m) :
      (Gauge.across N D L m n he a).val = partner a.val := by
    subst n
    rfl
  subst i
  ext a
  apply Subtype.ext
  exact (ha (D-j) j (by omega) a).symm

variable {q : ℕ} (h : (k:ℤ)+1+1+(q+1)+1 = D)

theorem dualRead_pair (b : (X).Col ((k:ℤ)+1+1+1)) :
    dualRead h b = b ∘ (Point.gridPair N D L (k+1) (q+1) (by omega)).upper.symm := by
  unfold dualRead
  rw [matching_across]
  rfl

end
end PolymerGas.Thermal
