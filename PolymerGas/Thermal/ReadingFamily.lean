import PolymerGas.Thermal.DressedSupport
import PolymerGas.Thermal.DressedOrder
import PolymerGas.Thermal.DressedClass

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Matrix
variable {D L N b : ℕ} [NeZero L] [NeZero N] {p : ℤ}

/-- Readings in one family agree after right multiplication by the
test projector. Their supports stay disjoint after enlargement by R. -/
def ReadingFamily {I : Type} [Fintype I] [DecidableEq I] (R : Finset I → Finset I) (Q : Op N I)
    (U : Fin b → Op N I) : Prop :=
  (∀ i, (U i)ᴴ * U i = 1 ∧ U i ^ N = 1) ∧
  (∀ i j, Commute (U i) (U j)) ∧
  (∀ i j, U i * Q = U j * Q) ∧
  ∃ S : Fin b → Finset I, (∀ i, OnSites (S i) (U i)) ∧
    ∀ i j, i ≠ j → Disjoint (R (S i)) (R (S j))

def HasReadings {I : Type} [Fintype I] [DecidableEq I] (b : ℕ) (R : Finset I → Finset I) (Q : Op N I) : Prop :=
  ∃ U V : Fin b → Op N I, ReadingFamily R Q U ∧ ReadingFamily R Q V ∧
    ∀ i j, U i * V j = ZMod.stdAddChar (1 : ZMod N) • (V j * U i)

theorem separated_tubes (S : Fin b → Finset (Cell D L p)) (j : Fin D) (r R : ℕ)
    (hs : ∀ i, ∀ a ∈ S i, a.val.1 j = center L (r+R) i)
    (hl : b * (2*(r+R)+1) ≤ L) :
    ∀ i k, i ≠ k → Disjoint (tube R (tube r (S i))) (tube R (tube r (S k))) :=
  fun i k hik => tube_separated j (hs i) (hs k) (centers_separated hl hik)

end
end PolymerGas.Thermal
