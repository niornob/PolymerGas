import PolymerGas.Thermal.BasisPin
import PolymerGas.Thermal.PinnedBasis

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Duality Matrix

/-- A normalized vector on at most C sites whose entire outside tensor
factor lies in the fixed space of the measured event. -/
def HasLocalPin {N : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    [NeZero N] (M : Op N A) (C : ℕ) : Prop :=
  ∃ (U : Finset A) (v : (U → ZMod N) → ℂ), U.card ≤ C ∧ star v ⬝ᵥ v = 1 ∧
    let Q := localPin (quditSplit N U) v
    Q ≠ 0 ∧ Qᴴ = Q ∧ Q * Q = Q ∧ M * Q = Q

theorem local_pin_intro {N : ℕ} [NeZero N] {A : Type} [Fintype A] [DecidableEq A]
    {M : Op N A} {C : ℕ} {U : Finset A} {v : (U → ZMod N) → ℂ}
    (hc : U.card ≤ C) (hv : star v ⬝ᵥ v = 1)
    (hm : M * localPin (quditSplit N U) v = localPin (quditSplit N U) v) :
    HasLocalPin M C :=
  ⟨U,v,hc,hv,localPin_ne _ _ hv,localPin_adjoint _ _,localPin_idem _ _ hv,hm⟩

variable {N D L k q : ℕ} [NeZero N] [NeZero L] [Nontrivial (ZMod N)]
    (h : (k:ℤ)+1+1+(q+1)+1 = D)
local notation "X" => torus (ZMod N) D L

theorem electric_local_pin (hk : k+1 < D) (hl : 7 ≤ L) :
    HasLocalPin (event (X) (k+1) (electricWinding k)) (pinCost D k * L^(k+1)) := by
  obtain ⟨U,j,hU,hj⟩ := electric_pins (N := N) hk hl
  exact local_pin_intro hU (unit_wave (quditSplit N U j).1) (wave_pin U j hj)

theorem magnetic_local_pin (hl : 7 ≤ L) :
    HasLocalPin (event (X) (k+1) (magneticWinding h)) (pinCost D q * L^(q+1)) := by
  obtain ⟨U,j,hU,hj⟩ := magnetic_pins (N := N) h hl
  refine local_pin_intro hU ?_ (single_pin U j hj)
  rw [dotProduct_single_one,Pi.star_apply,Pi.single_eq_same,star_one]

theorem winding_pins (hl : 7 ≤ L) :
    HasLocalPin (event (X) (k+1) (electricWinding k)) (pinCost D k * L^(k+1)) ∧
    HasLocalPin (event (X) (k+1) (magneticWinding h)) (pinCost D q * L^(q+1)) :=
  ⟨electric_local_pin (by omega) hl,magnetic_local_pin h hl⟩

end
end PolymerGas.Thermal
