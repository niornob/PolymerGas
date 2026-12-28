import PolymerGas.Activity.FlatData
import PolymerGas.Gauge.CocycleCount

/-! Cohomology in spatial degree p+1 and the number of free vertical labels. -/

namespace PolymerGas.Activity
open Cubical Spacetime
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℤ) (M : ℕ) [NeZero M]

abbrev Cohomology :=
  LinearMap.ker (X.d (p+1)) ⧸ LinearMap.range
    ((X.d p).codRestrict (LinearMap.ker (X.d (p+1))) (X.d_d p))

omit [NeZero N] in
theorem spatial_quotient :
    Nat.card (LinearMap.ker (X.d (p+1))) =
      Nat.card (Cohomology X p) * Nat.card (LinearMap.range (X.d p)) := by
  rw [mul_comm]
  exact Gauge.codomain_count (LinearMap.ker (X.d (p+1))) (X.d p) (X.d_d p)

theorem vertical_count :
    Nat.card (ZMod M → X.Col p) = N ^ (M * Fintype.card (X.cell p)) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, ZMod.card, ← pow_mul, mul_comm]

end
end PolymerGas.Activity
