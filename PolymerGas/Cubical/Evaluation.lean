import PolymerGas.Geometry.Homology

namespace PolymerGas.Cubical

open Matrix
noncomputable section

variable {R : Type} [CommRing R]

/-- Evaluation of a cocycle on homology classes. -/
def evaluate (X : Cellular R) (p : ℤ) (w : X.Col (p+1)) (hw : X.d (p+1) w = 0) :
    (X.presentation p).H →ₗ[R] R := by
  let φ : (X.presentation p).Cycle →ₗ[R] R :=
    { toFun := fun z => w ⬝ᵥ z.val
      map_add' := by intro z z'; change w ⬝ᵥ (z.val + z'.val) = _; exact dotProduct_add w z.val z'.val
      map_smul' := by intro a z; change w ⬝ᵥ (a • z.val) = _; rw [dotProduct_smul]; rfl }
  exact (X.presentation p).B.liftQ φ (by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    change w ⬝ᵥ X.boundary (p+1) x = 0
    rw [← X.stokes (p+1) w x, hw, zero_dotProduct])

theorem evaluate_proj (X : Cellular R) (p : ℤ) (w : X.Col (p+1))
    (hw : X.d (p+1) w = 0) (z : (X.presentation p).Cycle) :
    evaluate X p w hw ((X.presentation p).proj z) = w ⬝ᵥ z.val := by
  simp [evaluate]

end
end PolymerGas.Cubical
