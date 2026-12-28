import PolymerGas.Point.GridPair
import PolymerGas.Point.OrientModes

/-! Pull sources to the ordinary grid, including the orientation of each cell. -/

namespace PolymerGas.Point
open Quantum Duality Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
local notation "R" => ZMod N
local notation "X" => torus R D L
local notation "Y" => dualGrid R D L

def cellMode (N : ℕ) {D L : ℕ} {p : ℤ} (b : Cell D L p) :=
  unitMode (orientation (ZMod N) b.val.2) (orientation_square _ _)

def gridModes (p : ℤ) (g : (Y).cell p → ZMod N → ℂ) (b : (X).cell p) :=
  gridPull p g b ∘ cellMode N b

omit [NeZero N] [NeZero L] in
theorem cell_mode_zero {p : ℤ} (b : Cell D L p) : cellMode N b 0 = 0 :=
  unit_mode_zero _ _

omit [NeZero N] in
theorem grid_modes_zero (p : ℤ) : gridModes (N := N) (D := D) (L := L) p 0 = 0 := rfl

omit [NeZero N] in
theorem grid_modes_constant (p : ℤ) (g : (Y).cell p → ZMod N → ℂ)
    (hg : ∀ b, g b 0 = 0) (b : (X).cell p) : gridModes p g b 0 = 0 := by
  rw [gridModes,Function.comp_apply,cell_mode_zero]
  exact hg _

end
end PolymerGas.Point
