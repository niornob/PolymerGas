import PolymerGas
open PolymerGas Matrix
open scoped Classical
noncomputable section
-- Read both transposes in B.1 literally in the oriented bases.
example {R : Type} [CommRing R] {X : Cellular R} (Y : Dual X) (p : ℤ) :
    (∀ x, X.d p (Y.vartheta p x) = Y.vartheta (p+1) (Y.boundary p x)) ∧
    (∀ x, Y.vartheta p (Y.d p x) = (((X.bd p)ᵀ)ᵀ).mulVecLin (Y.vartheta (p+1) x)) ∧
    (∀ x, X.d p (Y.vartheta p x) = Y.vartheta (p+1) ((((Y.bd p)ᵀ)ᵀ).mulVecLin x)) := by
  simpa only [Matrix.transpose_transpose] using Y.intertwine p

example : (Cubical.TimeBlocks.balanced 6 4 (by decide)).cut 2 = 4 := by rfl
end
