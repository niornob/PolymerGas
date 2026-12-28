import PolymerGas.Thermal.Measurement
import PolymerGas.Thermal.Probability
import PolymerGas.Thermal.RegularGrid

namespace PolymerGas.Thermal
open Matrix ZMod Quantum Duality Spacetime Gas Pressure Filter Topology
open scoped Classical ComplexOrder
noncomputable section

variable {N k s : ℕ} [NeZero N] {X Y : Cellular (ZMod N)}
    (P : SpatialPair X Y (k+1) s) (u : HermitianData X (k+1)) {β : ℝ} (hb : 0 ≤ β)
    (n : ℕ) (E : Set (X.Col ((k:ℤ)+1) × X.Col ((k:ℤ)+1+1+1)))

/-- The state has n+1 factors. The extra slab makes n+2 steps in this sum. -/
def restrictedSum (β : ℝ) (n : ℕ)
    (E : Set (X.Col ((k:ℤ)+1) × X.Col ((k:ℤ)+1+1+1))) :=
  closedSum (unmarked X (k+1) u.J u.K u.g u.f (↑(β/((n+1:ℕ):ℝ))) n) E

include P hb

theorem unrestricted_ne : restrictedSum u β n Set.univ ≠ 0 := by
  let G := unmarked X (k+1) u.J u.K u.g u.f (↑(β/((n+1:ℕ):ℝ))) n
  have ht : 0 < (rawSum G Set.univ).re := by
    rw [raw_univ,unmarked_trace _ _ _ _ _ _ _ P]
    exact (positive_transfer u P hb (n+1)).1
  have hg : RegularGrid G := unmarked_regular u _ _
  rw [closed_cut _ _ hg] at ht
  change closedSum G Set.univ ≠ 0
  intro h
  rw [h,mul_zero] at ht
  exact lt_irrefl _ ht

/-- All joint events, with the same unmarked weights and the canonical
phase of the total chains in the two boundary classes. -/
theorem syndrome_ratio :
    restrictedSum u β n Set.univ ≠ 0 ∧
    trace (event X (k+1) E * symState X (k+1) u.J u.K u.g u.f β (n+1)) =
      restrictedSum u β n E / restrictedSum u β n Set.univ ∧
    0 ≤ probability X (k+1) E (symState X (k+1) u.J u.K u.g u.f β (n+1)) ∧
    probability X (k+1) E (symState X (k+1) u.J u.K u.g u.f β (n+1)) ≤ 1 := by
  refine ⟨unrestricted_ne P u hb n,?_,probability_bounds P E (sym_density P u hb (n+1))⟩
  have hr := unmarked_regular u (β/((n+1:ℕ):ℝ)) n
  rw [event_ratio _ _ _ _ _ _ _ P,closed_cut _ _ hr,closed_cut _ Set.univ hr,
    mul_div_mul_left _ _ (gridFactor_ne _ hr)]
  rfl

theorem ratio_limit :
    Tendsto (fun n => (restrictedSum u β n E / restrictedSum u β n Set.univ).re)
      atTop (𝓝 (probability X (k+1) E (gibbsState X (k+1) u.J u.K u.g u.f β))) := by
  simp_rw [← fun n => (syndrome_ratio P u hb n E).2.1]
  exact (probability_limit P u hb E).comp (tendsto_add_atTop_nat 1)

end
end PolymerGas.Thermal
