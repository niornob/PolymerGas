import PolymerGas.Thermal.OrientedCollar
import PolymerGas.Thermal.LabelRestriction
import PolymerGas.Thermal.SingleSpecies
import PolymerGas.Thermal.ReadPair

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Matrix Duality

variable {N D L k q : ℕ} [NeZero N] [NeZero L] [Nontrivial (ZMod N)]
    (h : (k:ℤ)+1+1+(q+1)+1 = D)
local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L
local notation "I" => Cellular.cell (X) (((k+1:ℕ):ℤ)+1)

def pinCost (D k : ℕ) := checkCost D k * (2 * ((D:ℤ)-((k:ℤ)+1)).toNat)

omit [NeZero N] [Nontrivial (ZMod N)] in
theorem pin_card {A : Cellular (ZMod N)} (B : Grid A D L)
    (hinj : Function.Injective (B.coord ((k:ℤ)+1+1)))
    {S : Finset (A.cell ((k:ℤ)+1))} (hs : S.card ≤ checkCost D k * L^(k+1)) :
    (incident A ((k:ℤ)+1) S).card ≤ pinCost D k * L^(k+1) := by
  refine (incident_card B hinj S).trans ((Nat.mul_le_mul_right _ hs).trans ?_)
  rw [pinCost,mul_right_comm]

theorem electric_pins (hk : k+1 < D) (hl : 7 ≤ L) :
    ∃ (U : Finset I) (j : I → ZMod N), U.card ≤ pinCost D k * L^(k+1) ∧
      ∀ x : I → ZMod N, (∀ b ∈ U, x b = j b) →
        event (X) (k+1) (electricWinding k) *ᵥ wave x = wave x := by
  obtain ⟨P,hP⟩ := primal_prescription (N := N) hk hl
  obtain ⟨j,hj⟩ := @star_restriction N (k+1) (X) P.checks P.fill
  refine ⟨_,j,pin_card (k := k) (G) (fun _ _ h => h) hP,?_⟩
  intro x hx
  exact electric_event_wave {z | Winds (X) k ((G).touch ((k:ℤ)+1)) z} x
    (P.forces _ (hj x hx))

theorem magnetic_pins (hl : 7 ≤ L) :
    ∃ (U : Finset I) (u : I → ZMod N), U.card ≤ pinCost D q * L^(q+1) ∧
      ∀ x : I → ZMod N, (∀ b ∈ U, x b = u b) →
        event (X) (k+1) (magneticWinding h) *ᵥ Pi.single x 1 = Pi.single x 1 := by
  obtain ⟨P,hP⟩ := dual_prescription (N := N) (k := q) (D := D) (by omega) hl
  let B := Point.gridPair N D L (k+1) (q+1) (by omega)
  obtain ⟨u,hu⟩ := flux_restriction B P.checks P.fill
  refine ⟨(incident (Y) ((q:ℤ)+1) P.checks).image B.middle.symm,u,
    Finset.card_image_le.trans (pin_card (k := q) (H) (gridCell _ _ _ _).symm.injective hP),?_⟩
  intro x hx
  apply magnetic_event_basis B {z | Winds (Y) q ((H).touch ((q:ℤ)+1)) (dualRead h z)}
  apply P.forces
  rw [dualRead_pair]
  exact hu x hx

end
end PolymerGas.Thermal
