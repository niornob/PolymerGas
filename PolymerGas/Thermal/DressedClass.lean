import PolymerGas.Thermal.GoodCode
import PolymerGas.Thermal.Dressing
import PolymerGas.Quantum.Logicals

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Duality Matrix
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D) (t : ℕ) (hL : 2*t+2 < L)
local notation "X" => torus (ZMod N) D L
local notation "Z" => dual (ZMod N) D L
local notation "P" => Point.gridPair N D L (k+1) (q+1) (by omega)
local notation "R" => sectorRepair (N := N) h t hL
local notation "W" => dress (X) (k+1) (R)
local notation "E" => event (X) (k+1) (goodEvent h t)
local notation "C" => LinearMap.ker (Cellular.boundary (X) ((k+1:ℕ):ℤ))
local notation "F" => LinearMap.ker (Dual.boundary (Z) (((k+1:ℕ):ℤ)+1))

theorem dressed_agree (U V : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1)))
    (hu : ∀ v ∈ code (X) (k+1), U *ᵥ v = V *ᵥ v) :
    (W) U * (E) = (W) V * (E) :=
  dress_agree (P) (R) U V _ (good_sector_code h t hL) hu

theorem dressed_wilson_class (ν ν' : C)
    (he : ((X).presentation (k+1)).proj ν = ((X).presentation (k+1)).proj ν') :
    (W) (wilson (X) (k+1) ν.val) * (E) = (W) (wilson (X) (k+1) ν'.val) * (E) :=
  dressed_agree h t hL _ _ fun _ hv => wilson_class (k+1) ν ν' he hv

theorem dressed_thooft_class (μ μ' : F)
    (he : (dualSpatial (k+1) (Z)).proj μ = (dualSpatial (k+1) (Z)).proj μ') :
    (W) (thooft (k+1) (Z) μ.val) * (E) = (W) (thooft (k+1) (Z) μ'.val) * (E) :=
  dressed_agree h t hL _ _ fun _ hv => thooft_class (k+1) (Z) μ μ' he hv

end
end PolymerGas.Thermal
