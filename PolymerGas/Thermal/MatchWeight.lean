import PolymerGas.Thermal.MatchSums
import PolymerGas.Thermal.UnpairMatch

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Pressure Quantum

variable {b B a r N D L : ℕ} [NeZero b] [NeZero B] [NeZero a] [NeZero L] [NeZero N]
    {q : ℕ} {c : ZMod B} {C : TimeCover b B a}

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "V" => dual (ZMod N) D L

variable {k : ℕ} (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (t : ℝ)

include h u in
theorem match_electric {z : Spacetime.Col (X) ((k:ℤ)+1) (B*a)}
    {w : Spacetime.Col (X) ((k:ℤ)+1) (b*a)}
    (hz : ChainMatch C false r c z w) (hr : 2*r < b) :
    plainE (k := k) u t (B*a) z = plainE (k := k) u t (b*a) w := by
  refine (congrFun (plain_weights (M := B*a) h u t).1 z).symm.trans
    (Eq.trans ?_ (congrFun (plain_weights (M := b*a) h u t).1 w))
  exact hz.product_eq hr
    (fun i => Gas.electric (gridV (plainSteps u t (B*a)) i))
    (fun i => Gas.electric (gridV (plainSteps u t (b*a)) i))
    (by intro i; cases i <;> rfl)
    (fun i => Gas.electric_zero _ ((plain_regular u t (b*a)).2 i))

theorem match_magnetic {z : Spacetime.Col (Y) (q+1) (B*a)}
    {w : Spacetime.Col (Y) (q+1) (b*a)}
    (hz : ChainMatch C true r c z w) (hr : 2*r < b) :
    plainM (k := k) h u t (B*a) z = plainM (k := k) h u t (b*a) w := by
  refine (congrFun (plain_weights (M := B*a) h u t).2 z).symm.trans
    (Eq.trans ?_ (congrFun (plain_weights (M := b*a) h u t).2 w))
  exact (unpair_match h hz).product_eq hr
    (fun i => Gas.magnetic (gridW (plainSteps u t (B*a)) i))
    (fun i => Gas.magnetic (gridW (plainSteps u t (b*a)) i))
    (by intro i; cases i <;> rfl)
    (fun i => Gas.magnetic_zero _ ((plain_regular u t (b*a)).1 i))

end
end PolymerGas.Thermal
