import PolymerGas.Thermal.ClearRegion
import PolymerGas.Thermal.FixedStep

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Pressure Duality
open scoped Matrix.Norms.L2Operator
variable {N D L p : ℕ} [NeZero N] [NeZero L]
local notation "X" => torus (ZMod N) D L
variable (u : HermitianData (torus (ZMod N) D L) p)
    (U : Finset ((torus (ZMod N) D L).cell (p+1))) {C s : ℝ}

omit [NeZero N] in
theorem checks_meeting (hp : p+1 ≤ D) :
    (lowerIncident (X) p U).card + (incident (X) (p+1) U).card ≤ U.card * (2*D) := by
  let B := primalGrid (ZMod N) D L
  refine (Nat.add_le_add (lowerIncident_card (p := p) B (fun _ _ h => h) U)
    (incident_card (p := (p:ℤ)+1) B (fun _ _ h => h) U)).trans ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem region_cost (hp : p+1 ≤ D) (hC : 0 ≤ C)
    (hj : ∀ a, ‖u.J a‖ ≤ C) (hk : ∀ c, ‖u.K c‖ ≤ C)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase 0, (‖u.g b j‖ + ‖u.f b j‖) ≤ s) :
    editCost u (clearRegion u U) ≤ (2 * D * C + s) * U.card := by
  have h : ((lowerIncident (X) p U).card:ℝ) + (incident (X) (p+1) U).card ≤
      (U.card:ℝ) * (2*D) := by exact_mod_cast checks_meeting U hp
  refine (clear_edit u U hj hk hs).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_right h hC)
    (le_refl ((U.card:ℝ)*s))).trans_eq (by ring)

theorem deletion_norm (hp : p+1 ≤ D) (hC : 0 ≤ C)
    (hj : ∀ a, ‖u.J a‖ ≤ C) (hk : ∀ c, ‖u.K c‖ ≤ C)
    (hs : ∀ b, ∑ j ∈ Finset.univ.erase 0, (‖u.g b j‖ + ‖u.f b j‖) ≤ s) :
    let w := clearRegion u U
    ‖Hz (X) p u.K u.f - Hz (X) p w.K w.f‖ + ‖Hx (X) p u.J u.g - Hx (X) p w.J w.g‖ ≤
      (2 * D * C + s) * U.card :=
  (deletion_bound u _).trans (region_cost u U hp hC hj hk hs)

end
end PolymerGas.Thermal
