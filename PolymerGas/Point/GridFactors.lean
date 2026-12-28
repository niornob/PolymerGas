import PolymerGas.Point.GridModes
import PolymerGas.Point.StaticUnits
import PolymerGas.Trace.Neutral

/-! Removing the cubical signs preserves both slice weights, including the signed time difference. -/

namespace PolymerGas.Point
open Quantum Duality Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
local notation "R" => ZMod N
local notation "X" => torus R D L
local notation "Y" => dualGrid R D L
theorem grid_horizontal (p : ℕ) (τ : ℂ) (K : (Y).cell (p+1+1) → ℂ)
    (f : (Y).cell (p+1) → ZMod N → ℂ) (u : (Y).Col (p+1)) :
    horizontal X p τ (gridPull (p+1+1) K) (gridModes (p+1) f) (removeSigns N D L (p+1) u) =
      horizontal Y p τ K f u := by
  unfold horizontal
  apply congrArg₂ (· * ·)
  · apply Fintype.prod_equiv (gridCell R D L (p+1+1))
    intro c
    change Wpar τ (K (gridCell R D L (p+1+1) c)) ((X).d (p+1) (unsign R (p+1) u) c) = _
    rw [unsign_d]
    exact (static_units _ (orientation_square R c.val.2) _ _ _).1
  · apply Fintype.prod_equiv (gridCell R D L (p+1))
    intro b
    exact unit_parallel _ (orientation_square R b.val.2) τ (f (gridCell R D L (p+1) b)) _

theorem grid_vertical (p : ℕ) (τ : ℂ) (J : (Y).cell p → ℂ)
    (g : (Y).cell (p+1) → ZMod N → ℂ) (y : (Y).Col (p+1)) (n : (Y).Col p) :
    vertical X p τ (gridPull p J) (gridModes (p+1) g) (removeSigns N D L (p+1) y)
      (removeSigns N D L p n) = vertical Y p τ J g y n := by
  unfold vertical
  apply congrArg₂ (· * ·)
  · apply Fintype.prod_equiv (gridCell R D L p)
    intro a
    exact (static_units _ (orientation_square R a.val.2) _ _ _).2
  · apply Fintype.prod_equiv (gridCell R D L (p+1))
    intro b
    let j := gridCell R D L (p+1) b
    let e := orientation R b.val.2
    have hh : (X).d p (removeSigns N D L p n) b + (-1 : R)^(p+1) * removeSigns N D L (p+1) y b =
        e * ((Y).d p n j + (-1 : R)^(p+1) * y j) := by
      change (X).d p (unsign R p n) b + (-1 : R)^(p+1) * (e * y j) = _
      rw [unsign_d,mul_add,mul_left_comm ((-1 : R)^(p+1)) e]
    rw [hh]
    exact unit_transverse e (orientation_square R b.val.2) p τ (g j) _

end
end PolymerGas.Point
