import PolymerGas.Thermal.OrientedPiece
import PolymerGas.Thermal.SheetCollar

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

theorem dual_prescription (hk : k+1 < D) (hl : 7 ≤ L) :
    ∃ P : Prescription (Y) k ((H).touch ((k:ℤ)+1)),
      P.checks.card ≤ checkCost D k * L^(k+1) := by
  obtain ⟨P,hP⟩ := primal_prescription (N := N) hk hl
  let E := gridCell (ZMod N) D L ((k:ℤ)+1)
  let f := (removeSigns N D L ((k:ℤ)+1+1)).symm P.fill
  refine ⟨⟨P.checks.image E,f,?_⟩,Finset.card_image_le.trans hP⟩
  intro z hz
  apply winding_oriented
  apply P.forces
  intro i hi
  have he : removeSigns N D L ((k:ℤ)+1+1) f = P.fill :=
    LinearEquiv.apply_symm_apply _ _
  rw [← he,signs_boundary]
  change orientation (ZMod N) i.val.2 * z (E i) =
    orientation (ZMod N) i.val.2 * (Y).boundary ((k:ℤ)+1) f (E i)
  rw [hz _ (Finset.mem_image_of_mem _ hi)]

end
end PolymerGas.Thermal
