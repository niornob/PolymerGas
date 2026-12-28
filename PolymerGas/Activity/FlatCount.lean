import PolymerGas.Activity.Cohomology
import PolymerGas.Activity.SlabCount

/-! A flat cochain contributes exactly the cohomology multiplicity after the slab factors cancel. -/

namespace PolymerGas.Activity
open Cubical Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℤ) (M : ℕ) [NeZero M]

theorem flat_count :
    Nat.card (LinearMap.ker ((product X M).d p)) =
      Nat.card (Cohomology X p) * N ^ (M * Fintype.card (X.cell p)) := by
  have he : Nat.card (Slabs X p M) * Nat.card (LinearMap.range (X.d p)) =
      N ^ (M * Fintype.card (X.cell p)) :=
    (slab_count (X.d p) M).trans (vertical_count X p M)
  rw [flat_data_count,spatial_quotient,mul_assoc,mul_comm (Nat.card (LinearMap.range _)),he]

theorem cohomology_pos : 0 < Nat.card (Cohomology X p) := Nat.card_pos

end
end PolymerGas.Activity
