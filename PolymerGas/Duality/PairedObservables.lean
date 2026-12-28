import PolymerGas.Duality.ObservableProduct
import PolymerGas.Duality.Stabilizers

/-! The two joint outcomes exchange roles, with their labels unchanged. -/
namespace PolymerGas.Duality
open Quantum Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}

def electricOutcome (X : Cellular (ZMod N)) (p : ℕ) (a : X.Col p) :=
  joint (Quantum.star X p) a

def magneticOutcome (X : Cellular (ZMod N)) (p : ℕ) (b : X.Col (p+1+1)) :=
  joint (plaquette X p) b

theorem outcomes_commute (a : X.Col p) (b : X.Col (p+1+1)) :
    Commute (electricOutcome X p a) (magneticOutcome X p b) := by
  unfold electricOutcome magneticOutcome joint
  apply Commute.list_prod_left
  intro U hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  apply Commute.list_prod_right
  intro V hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact spectral_commute (checks_commute X p i j) _ _

namespace SpatialPair

variable (P : SpatialPair X Y p s)

abbrev basis := fourierBasis (rowLabels P.middle (s+1) N)

theorem D_mul (A C : Op N (X.cell (p+1))) :
    P.D (A*C) = if (p+1+(s+1))%2 = 1 then P.D A * P.D C else P.D C * P.D A :=
  P.basis.exchange_mul (p+1+(s+1)) A C

theorem D_electric (a : X.Col p) :
    P.D (electricOutcome X p a) = magneticOutcome Y s (a ∘ P.lower.symm) :=
  P.basis.exchange_joint (p+1+(s+1)) P.lower (Quantum.star X p) (plaquette Y s)
    P.D_star (plaquettes_commute (X := Y) (p := s)) a

theorem D_magnetic (b : X.Col (p+1+1)) :
    P.D (magneticOutcome X p b) = electricOutcome Y s (b ∘ P.upper.symm) :=
  P.basis.exchange_joint (p+1+(s+1)) P.upper (plaquette X p) (Quantum.star Y s)
    P.D_plaquette (stars_commute (X := Y) (p := s)) b

theorem D_joint (a : X.Col p) (b : X.Col (p+1+1)) :
    P.D (electricOutcome X p a * magneticOutcome X p b) =
      electricOutcome Y s (b ∘ P.upper.symm) * magneticOutcome Y s (a ∘ P.lower.symm) := by
  rw [D_mul, D_electric, D_magnetic]
  split
  · exact (outcomes_commute _ _).symm.eq
  · rfl

theorem D_Ue (τ : ℂ) (J : X.cell p → ℂ) (a : X.Col p) :
    P.D (Ue X p τ J a) = Um Y s τ (J ∘ P.lower.symm) (a ∘ P.lower.symm) :=
  P.basis.exchange_twists (p+1+(s+1)) P.lower (Quantum.star X p) (plaquette Y s)
    P.D_star (plaquettes_commute (X := Y) (p := s)) τ J a

theorem D_Um (τ : ℂ) (K : X.cell (p+1+1) → ℂ) (b : X.Col (p+1+1)) :
    P.D (Um X p τ K b) = Ue Y s τ (K ∘ P.upper.symm) (b ∘ P.upper.symm) :=
  P.basis.exchange_twists (p+1+(s+1)) P.upper (plaquette X p) (Quantum.star Y s)
    P.D_plaquette (stars_commute (X := Y) (p := s)) τ K b

end SpatialPair
end
end PolymerGas.Duality
