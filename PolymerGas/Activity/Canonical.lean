import PolymerGas.Activity.PairPhase
import PolymerGas.Geometry.Linking

/-! Compare the phase of a small pair with the boundary pairing of B.3.
The magnetic boundary is expressed in the original paired coordinates. -/

namespace PolymerGas.Activity
open Cubical Spacetime ZMod
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {T : TimeBlocks M m} {p q : ℤ}
    (h : p+1+1+(q+1)+1 = D) (hp : 1 < p+1+1) (hq : 1 < q+1+1)
    (x : Electric T N D L p) (y : Magnetic T N D L q)

def primalBd : ((product (torus (ZMod N) D L) M).presentation p).B :=
  ((product (torus (ZMod N) D L) M).presentation p).bd.rangeRestrict (filling hp x)

private theorem complementary {p q : ℤ} {D : ℕ} (e : p+1+1+(q+1)+1 = D) :
    p+1+(q+1+1)+1 = D := by omega

def dualBd :
    ((productDual (torus (ZMod N) D L) M).presentation p).B :=
  ((productDual (torus (ZMod N) D L) M).presentation p).bd.rangeRestrict
    (unpair (p := p+1) (complementary h) (filling hq y))

theorem primalBd_val : (primalBd hp x).val.val = x.val :=
  filling_boundary hp x

theorem dualBd_val : (dualBd h hq y).val.val = unpair h y.val :=
  unpair_filling h hq y

theorem pairPhase_canonical : pairPhase h hp x y =
    stdAddChar (-((productDual (torus (ZMod N) D L) M).intersections p).canonical
      (dualBd h hq y) (primalBd hp x)) := by
  rw [((productDual (torus (ZMod N) D L) M).intersections p).boundary_linking
    (dualBd h hq y) (primalBd hp x)
    (unpair (p := p+1) (by omega) (filling hq y)) (filling hp x) rfl rfl |>.1]
  change pairPhase h hp x y = stdAddChar (-((dualBd h hq y).val.val ⬝ᵥ filling hp x))
  rw [dualBd_val]
  rfl

end
end PolymerGas.Activity
