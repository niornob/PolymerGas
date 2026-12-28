import PolymerGas.Activity.SpatialCount
import PolymerGas.Activity.Cohomology
import PolymerGas.Cubical.Homology

/-! The spatial topological multiplicity has no volume factor. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

variable (N D L : ℕ) [NeZero N] [NeZero L]

theorem torus_cohomology (k : ℕ) :
    Nat.card (Cohomology (torus (ZMod N) D L) ((k:ℤ)+1)) = N ^ D.choose (k+2) := by
  let X := torus (ZMod N) D L
  have he := (spatial_quotient X ((k:ℤ)+1)).symm.trans (spatial_count N D L ((k:ℤ)+1))
  have hc := Nat.eq_of_mul_eq_mul_right
    (show 0 < Nat.card (LinearMap.range (X.d ((k:ℤ)+1))) from Nat.card_pos) he
  rw [hc, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    direction_count D (k+2) _ (by omega)]

omit [NeZero N] in
theorem torus_cell_bound (p : ℤ) :
    (Fintype.card ((torus (ZMod N) D L).cell p) : ℝ) ≤ 2^D * (L:ℝ)^D := by
  have hc : Fintype.card (Cell D L p) ≤ Fintype.card (Cube D L) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have he : Fintype.card (Cube D L) = 2^D * L^D := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, ZMod.card,
      mul_comm]
  exact_mod_cast hc.trans_eq he

end
end PolymerGas.Activity
