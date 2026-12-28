import PolymerGas.Duality.PairedObservables
import PolymerGas.Duality.Energy
import PolymerGas.Duality.Reversal

/-! Spectra, partition functions and joint measurement probabilities
under the same parameter map as the finite Trotter identity. -/
namespace PolymerGas.Duality
open Quantum Matrix
open scoped Classical
noncomputable section

/-- The algebraic ratio. For a Gibbs state the denominator is nonzero. -/
def reading {I : Type} [Fintype I] [DecidableEq I] (β : ℂ) (H A : Matrix I I ℂ) : ℂ :=
  trace (A * NormedSpace.exp ((-β) • H)) / trace (NormedSpace.exp ((-β) • H))

namespace SpatialPair

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s) (β : ℂ) (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
    (g h : X.cell (p+1) → ZMod N → ℂ)

def dualEnergy :=
  Hx Y s (P.dualJ K) (P.dualG h) + Hz Y s (P.dualK J) (P.dualH g)

theorem spectrum :
    (P.dualEnergy J K g h).charpoly = (Hx X p J g + Hz X p K h).charpoly := by
  rw [dualEnergy, ← D_energy]
  exact operator_charpoly P.middle (p+1) (s+1) _

theorem partition_dual :
    trace (NormedSpace.exp ((-β) • P.dualEnergy J K g h)) =
      trace (NormedSpace.exp ((-β) • (Hx X p J g + Hz X p K h))) := by
  rw [dualEnergy, ← D_energy]
  exact P.basis.partition_trace (p+1+(s+1)) _ β

theorem reading_dual (A : Op N (X.cell (p+1))) :
    reading β (Hx X p J g + Hz X p K h) A =
      reading β (P.dualEnergy J K g h) (P.D A) := by
  rw [reading, reading, partition_dual, dualEnergy, ← D_energy]
  exact congrArg (fun z => z / _) (P.basis.gibbs_trace (p+1+(s+1)) A
    (Hx X p J g + Hz X p K h) β).symm

theorem electric_measurement (a : X.Col p) :
    reading β (Hx X p J g + Hz X p K h) (electricOutcome X p a) =
      reading β (P.dualEnergy J K g h) (magneticOutcome Y s (a ∘ P.lower.symm)) := by
  rw [P.reading_dual, D_electric]

theorem magnetic_measurement (b : X.Col (p+1+1)) :
    reading β (Hx X p J g + Hz X p K h) (magneticOutcome X p b) =
      reading β (P.dualEnergy J K g h) (electricOutcome Y s (b ∘ P.upper.symm)) := by
  rw [P.reading_dual, D_magnetic]

theorem joint_measurement (a : X.Col p) (b : X.Col (p+1+1)) :
    reading β (Hx X p J g + Hz X p K h) (electricOutcome X p a * magneticOutcome X p b) =
      reading β (P.dualEnergy J K g h)
        (electricOutcome Y s (b ∘ P.upper.symm) * magneticOutcome Y s (a ∘ P.lower.symm)) := by
  rw [P.reading_dual, D_joint]

end SpatialPair
end
end PolymerGas.Duality
