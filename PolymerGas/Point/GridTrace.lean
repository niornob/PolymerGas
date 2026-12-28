import PolymerGas.Point.GridFactors

/-! Removing orientation signs at every time slice is a bijection of histories. -/

namespace PolymerGas.Point
open Quantum Duality Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L]
local notation "R" => ZMod N
local notation "X" => torus R D L
local notation "Y" => dualGrid R D L

theorem grid_trace (p : ℕ) (τ : ℂ) (J : (Y).cell p → ℂ) (K : (Y).cell (p+1+1) → ℂ)
    (g f : (Y).cell (p+1) → ZMod N → ℂ) (M : ℕ) [NeZero M] :
    Matrix.trace ((transfer Y p τ J K g f) ^ M) =
    Matrix.trace ((transfer X p τ (gridPull p J) (gridPull (p+1+1) K)
      (gridModes (p+1) g) (gridModes (p+1) f)) ^ M) := by
  rw [Trace.slices,Trace.slices]
  apply Fintype.sum_equiv (Equiv.piCongrRight fun _ : ZMod M =>
    (removeSigns N D L (p+1)).toEquiv)
  intro u
  apply Fintype.sum_equiv (Equiv.piCongrRight fun _ : ZMod M =>
    (removeSigns N D L p).toEquiv)
  intro n
  apply Finset.prod_congr rfl
  intro i _
  refine congrArg₂ (· * ·) (grid_horizontal p τ K f (u i)).symm ?_
  have hv := grid_vertical p τ J g (u (i+1) - u i) (n i)
  rw [map_sub] at hv
  exact hv.symm

end
end PolymerGas.Point
