import PolymerGas.Thermal.RefinedWeights
import PolymerGas.Thermal.WeightedRosters
import PolymerGas.Thermal.SyndromeRatio

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Pressure

variable {N D L k q m : ℕ} [NeZero N] [NeZero L] [NeZero m]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (β : ℝ) (n : ℕ)

local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

variable (T : TimeBlocks (n+2) m)
    (E : Set ((torus (ZMod N) D L).Col ((k:ℤ)+1) ×
      (torus (ZMod N) D L).Col ((k:ℤ)+1+1+1)))

def cutTest {M : ℕ} (a : Spacetime.Col (torus (ZMod N) D L) ((k:ℤ)+1+1) M)
    (b : Spacetime.Col (torus (ZMod N) D L) ((k:ℤ)+1) M) : ℂ :=
  if @readCut N (X) (k+1) M a b ∈ E then 1 else 0

omit [NeZero m] in
theorem restricted_test :
    restrictedSum u β n E =
    ∑ a : magneticClass (Spacetime.productDual (X) (n+2)) k 0,
    ∑ b : electricClass (Spacetime.product (X) (n+2)) k 0,
      testedTerm (gridW (fineSteps u β n)) (gridV (fineSteps u β n)) (cutTest E)
        a.val b.val := by
  unfold restrictedSum closedSum
  refine total_congr fun a => total_congr fun b => ?_
  unfold testedTerm neutral phase cutTest
  erw [dif_pos a.property,dif_pos b.property]
  split
  · rw [one_mul]; rfl
  · rw [zero_mul]

def eventGas (z : Spacetime.Col (X) ((k:ℤ)+1) (n+2) → ℂ)
    (v : Spacetime.Col (Y) ((q:ℤ)+1) (n+2) → ℂ) :=
  ∑ s : Full (G) T false k, ∑ t : Full (H) T true q,
    cutTest E (unpair h (Contact.assemble t).val) (Contact.assemble s).val *
      contribution h z v (roster s) (roster t)

theorem grid_rosters (W : Spacetime.Cell (X) ((k:ℤ)+1+1) (n+2) → ZMod N → ℂ)
    (V : Spacetime.Cell (X) ((k:ℤ)+1) (n+2) → ZMod N → ℂ)
    (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    (∑ a : magneticClass (Spacetime.productDual (X) (n+2)) k 0,
    ∑ b : electricClass (Spacetime.product (X) (n+2)) k 0,
      testedTerm W V (cutTest E) a.val b.val) =
      eventGas h n T E (wtE V) (fun y => wtM W (unpair h y)) := by
  refine Eq.trans ?_ ((tested_rosters h T W V (cutTest E) hw hv).trans ?_)
  · exact total_congr fun a => total_congr fun b => rfl
  · exact total_congr fun s => total_congr fun t => rfl

theorem restricted_gas :
    restrictedSum u β n E = eventGas h n T E (refinedE u β n) (refinedM h u β n) := by
  have hr : RegularGrid (fineSteps u β n) := unmarked_regular u _ _
  have hw := refined_weights h u β n
  exact (restricted_test u β n E).trans
    ((grid_rosters h n T E _ _ hr.1 hr.2).trans (congrArg₂ (eventGas h n T E) hw.1 hw.2))

theorem unrestricted_gas :
    restrictedSum u β n Set.univ = fullGas h (refinedE u β n) (refinedM h u β n) T := by
  rw [restricted_gas h u β n T]
  unfold eventGas fullGas
  exact total_congr fun s => total_congr fun t => by
    simp only [cutTest,Set.mem_univ,if_true,one_mul]

end
end PolymerGas.Thermal
