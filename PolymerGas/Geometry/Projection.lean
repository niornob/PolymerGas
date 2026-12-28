import PolymerGas.Geometry.SliceBoundary
import PolymerGas.Geometry.HomLift

/-! The sum of horizontal slices and the vertical coefficient at
any one cut descend separately through the homology quotient. -/
namespace PolymerGas.Spacetime
open Cubical
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) {M : ℕ} [NeZero M]

def spatialCycle (M : ℕ) [NeZero M] :
    ((product X M).presentation p).Cycle →ₗ[R] (X.presentation (p+1)).Cycle where
  toFun z := ⟨collapse X (p+1) z.val, cycle_collapse X p z.val z.property⟩
  map_add' u v := by
    apply Subtype.ext
    change (∑ i, (hor X (p+1) u.val i + hor X (p+1) v.val i)) = _
    rw [Finset.sum_add_distrib]
    rfl
  map_smul' r u := by
    apply Subtype.ext
    change (∑ i, r • hor X (p+1) u.val i) = _
    rw [← Finset.smul_sum]
    rfl

def cutCycle (i : ZMod M) :
    ((product X M).presentation p).Cycle →ₗ[R] (X.presentation p).Cycle where
  toFun z := ⟨vert X (p+1) z.val i, cycle_vert X p z.val z.property i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def spatialClass (M : ℕ) [NeZero M] :
    ((product X M).presentation p).H →ₗ[R] (X.presentation (p+1)).H :=
  ((product X M).presentation p).descend
    ((X.presentation (p+1)).proj.comp (spatialCycle X p M)) (by
      intro y
      apply ((X.presentation (p+1)).proj_zero_iff _).mpr
      exact ⟨collapse X (p+1+1) y, Subtype.ext (collapse_boundary X (p+1) y).symm⟩)

def cutClass (i : ZMod M) :
    ((product X M).presentation p).H →ₗ[R] (X.presentation p).H :=
  ((product X M).presentation p).descend ((X.presentation p).proj.comp (cutCycle X p i)) (by
    intro y
    apply ((X.presentation p).proj_zero_iff _).mpr
    exact ⟨vert X (p+1+1) y i, Subtype.ext (boundary_vert X (p+1) y i).symm⟩)

theorem spatial_proj (z : ((product X M).presentation p).Cycle) :
    spatialClass X p M (((product X M).presentation p).proj z) =
      (X.presentation (p+1)).proj (spatialCycle X p M z) := rfl

theorem cut_proj (i : ZMod M) (z : ((product X M).presentation p).Cycle) :
    cutClass X p i (((product X M).presentation p).proj z) =
      (X.presentation p).proj (cutCycle X p i z) := rfl

end
end PolymerGas.Spacetime
