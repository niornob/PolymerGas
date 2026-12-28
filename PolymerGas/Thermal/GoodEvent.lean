import PolymerGas.Thermal.ReadPair
import PolymerGas.Thermal.ProbabilityCompl

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Filter
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
local notation "X" => torus (ZMod N) D L

/-- Joint labels with both species bounded by t, including the empty label. -/
def goodEvent (t : ℕ) := (componentEvent (N := N) (L := L) h (t+1))ᶜ

open Matrix in
theorem good_projector (t : ℕ) :
    let E := event (X) (k+1) (goodEvent h t)
    Eᴴ = E ∧ E * E = E := by
  let P := Point.gridPair N D L (k+1) (q+1) (by omega)
  refine ⟨event_adjoint P _,?_⟩
  dsimp only
  rw [event_mul P,Set.inter_self]

theorem good_probability (t : ℕ) {ρ : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))}
    (hρ : Density ρ) :
    probability (X) (k+1) (goodEvent h t) ρ =
      1 - probability (X) (k+1) (componentEvent h (t+1)) ρ :=
  probability_complement (Point.gridPair N D L (k+1) (q+1) (by omega)) _ hρ

end
end PolymerGas.Thermal
