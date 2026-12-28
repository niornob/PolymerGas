import PolymerGas.Thermal.EssentialSheet
import PolymerGas.Thermal.Transverse
import PolymerGas.Thermal.PinnedCycle

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {N D L k : ℕ} [NeZero N] [NeZero L] [Nontrivial (ZMod N)]
    {p : ℤ}
local notation "X" => torus (ZMod N) D L
local notation "Y" => dualGrid (ZMod N) D L
local notation "G" => primalGrid (ZMod N) D L
local notation "H" => orientedGrid (ZMod N) D L

variable (S : Directions D (p+1)) (y : Vertex D L)

omit [NeZero N] in
theorem sheet_collar_axis {j : Fin D} (hj : j ∉ S.val) {i : Cell D L (p+1)}
    (hi : i ∈ collar (contact D L (p+1)) (sites (Cubical.sheet (ZMod N) S y))) :
    Span 1 (y j) (i.val.1 j) := by
  obtain ⟨u,hu,ht⟩ := (mem_collar _ _ _).mp hi
  obtain ⟨v,rfl⟩ := (sheet_mem (ZMod N) S y u).mp ((mem_sites _).mp hu)
  have ha := span_near (contact_step ht j)
  simpa [tile,embed,hj] using ha

omit [NeZero N] in
theorem separated_sheets {j : Fin D} (hj : j ∉ S.val) (hl : 7 ≤ L) :
    Disjoint (collar (contact D L (p+1)) (sites (Cubical.sheet (ZMod N) S 0)))
      (collar (contact D L (p+1)) (sites
        (Cubical.sheet (ZMod N) S (Pi.single j 4)))) := by
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  have ha := (sheet_collar_axis S _ hj hi).trans (sheet_collar_axis S _ hj hi').symm
  apply transverse_gap hl
  simpa using ha

def checkCost (D k : ℕ) := 2 * (D.choose (k+1) * 4^(k+1) - 1 + 1)

omit [NeZero N] in
theorem sheet_collar_card :
    (collar (contact D L (p+1)) (sites (Cubical.sheet (ZMod N) S y))).card ≤
      L^(p+1).toNat * (D.choose (p+1).toNat * 4^(p+1).toNat - 1 + 1) := by
  simpa only [sheet_sites] using collar_card _ (degree_bound D L (p+1))
    (sites (Cubical.sheet (ZMod N) S y))

theorem primal_prescription (hk : k+1 < D) (hl : 7 ≤ L) :
    ∃ P : Prescription (X) k ((G).touch ((k:ℤ)+1)),
      P.checks.card ≤ checkCost D k * L^(k+1) := by
  obtain ⟨T,j,hj⟩ := transverse_choice hk
  let z : Vertex D L := Pi.single j 4
  obtain ⟨f,hf⟩ := sheet_filling N T 0 z
  let C : Vertex D L → Finset ((X).cell ((k:ℤ)+1)) := fun v =>
    collar (contact D L ((k:ℤ)+1)) (sites (Cubical.sheet (ZMod N) T v))
  refine ⟨⟨C 0 ∪ C z,f,?_⟩,?_⟩
  · intro x hx
    apply forced_winding (sheet_cycle _ T 0) (sheet_obstruction T 0)
      (sheet_connected T 0) (collar_apart (separated_sheets T hj hl))
    intro i hi
    rw [hx i (Finset.mem_union_left _ hi),hf]
  · refine (Finset.card_union_le (C 0) (C z)).trans ?_
    refine (Nat.add_le_add (sheet_collar_card (N := N) T 0)
      (sheet_collar_card (N := N) T z)).trans ?_
    simp only [show ((k:ℤ)+1).toNat = k+1 by omega,checkCost]
    exact le_of_eq (by ring)

end
end PolymerGas.Thermal
