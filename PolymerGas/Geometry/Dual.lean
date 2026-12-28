import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic

/-! Appendix B. Degrees on the dual are indexed by complementary primal degree.
A coefficient column is simultaneously a chain and its basis cochain. -/

namespace PolymerGas

open Matrix
noncomputable section

/-- Finite cells in each degree. Entry (b,c) of the boundary counts the signed
occurrences of b in the boundary of c. Use empty types outside the cell range. -/
structure Cellular (R : Type) [CommRing R] where
  cell : ℤ → Type
  [finiteCell : ∀ p, Fintype (cell p)]
  bd : ∀ p, Matrix (cell p) (cell (p+1)) R
  square : ∀ p, bd p * bd (p+1) = 0

attribute [instance] Cellular.finiteCell

variable {R : Type} [CommRing R]

namespace Cellular

abbrev Col (X : Cellular R) (p : ℤ) := X.cell p → R

def boundary (X : Cellular R) (p : ℤ) : X.Col (p+1) →ₗ[R] X.Col p :=
  (X.bd p).mulVecLin

def d (X : Cellular R) (p : ℤ) : X.Col p →ₗ[R] X.Col (p+1) :=
  (X.bd p)ᵀ.mulVecLin

theorem boundary_apply (X : Cellular R) (p : ℤ) (x : X.Col (p+1)) (b : X.cell p) :
    X.boundary p x b = ∑ c, X.bd p b c * x c := rfl

theorem d_apply (X : Cellular R) (p : ℤ) (f : X.Col p) (c : X.cell (p+1)) :
    X.d p f c = ∑ b, X.bd p b c * f b := rfl

theorem stokes (X : Cellular R) (p : ℤ) (f : X.Col p) (c : X.Col (p+1)) :
    X.d p f ⬝ᵥ c = f ⬝ᵥ X.boundary p c := by
  change ((X.bd p)ᵀ *ᵥ f) ⬝ᵥ c = f ⬝ᵥ (X.bd p *ᵥ c)
  rw [mulVec_transpose, dotProduct_mulVec]

theorem boundary_boundary (X : Cellular R) (p : ℤ) (x : X.Col (p+1+1)) :
    X.boundary p (X.boundary (p+1) x) = 0 := by
  change X.bd p *ᵥ (X.bd (p+1) *ᵥ x) = 0
  rw [mulVec_mulVec, X.square, zero_mulVec]

theorem d_d (X : Cellular R) (p : ℤ) (f : X.Col p) :
    X.d (p+1) (X.d p f) = 0 := by
  change (X.bd (p+1))ᵀ *ᵥ ((X.bd p)ᵀ *ᵥ f) = 0
  rw [mulVec_mulVec, ← transpose_mul, X.square, transpose_zero, zero_mulVec]

end Cellular

/-- The dual cells at index p have physical degree n-p. The incidence condition
is entrywise and includes orientation and identified faces. -/
structure Dual (X : Cellular R) where
  cell : ℤ → Type
  [finiteCell : ∀ p, Fintype (cell p)]
  θ : ∀ p, cell p ≃ X.cell p
  bd : ∀ p, Matrix (cell (p+1)) (cell p) R
  incidence : ∀ p a b, bd p a b = X.bd p (θ p b) (θ (p+1) a)

attribute [instance] Dual.finiteCell

namespace Dual

variable {X : Cellular R} (Y : Dual X)

abbrev Col (p : ℤ) := Y.cell p → R

def boundary (p : ℤ) : Y.Col p →ₗ[R] Y.Col (p+1) := (Y.bd p).mulVecLin

def d (p : ℤ) : Y.Col (p+1) →ₗ[R] Y.Col p := (Y.bd p)ᵀ.mulVecLin

/-- Dual chains to primal cochains. In coordinates this is also θ sharp. -/
def vartheta (p : ℤ) : Y.Col p ≃ₗ[R] X.Col p :=
  LinearEquiv.funCongrLeft R R (Y.θ p).symm

theorem vartheta_apply (p : ℤ) (x : Y.Col p) (b : X.cell p) :
    Y.vartheta p x b = x ((Y.θ p).symm b) := rfl

theorem map_boundary (p : ℤ) (x : Y.Col p) :
    X.d p (Y.vartheta p x) = Y.vartheta (p+1) (Y.boundary p x) := by
  funext a
  rw [Cellular.d_apply, vartheta_apply]
  change _ = ∑ b, Y.bd p ((Y.θ (p+1)).symm a) b * x b
  apply Fintype.sum_equiv (Y.θ p).symm
  intro b
  rw [Y.incidence, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

theorem map_d (p : ℤ) (x : Y.Col (p+1)) :
    Y.vartheta p (Y.d p x) = X.boundary p (Y.vartheta (p+1) x) := by
  funext b
  rw [vartheta_apply, Cellular.boundary_apply]
  change (∑ a, Y.bd p a ((Y.θ p).symm b) * x a) = _
  apply Fintype.sum_equiv (Y.θ (p+1))
  intro a
  rw [Y.incidence, Equiv.apply_symm_apply, vartheta_apply, Equiv.symm_apply_apply]

/-- Proposition B.1. In basis coordinates dᵀ is the boundary, on either side. -/
theorem intertwine (p : ℤ) :
    (∀ x, X.d p (Y.vartheta p x) = Y.vartheta (p+1) (Y.boundary p x)) ∧
    (∀ x, Y.vartheta p (Y.d p x) = (X.bd p).mulVecLin (Y.vartheta (p+1) x)) ∧
    (∀ x, X.d p (Y.vartheta p x) = Y.vartheta (p+1) ((Y.bd p).mulVecLin x)) :=
  ⟨Y.map_boundary p, Y.map_d p, Y.map_boundary p⟩

theorem boundary_boundary (p : ℤ) (x : Y.Col p) :
    Y.boundary (p+1) (Y.boundary p x) = 0 := by
  apply (Y.vartheta (p+1+1)).injective
  rw [← map_boundary, ← map_boundary, X.d_d, map_zero]

/-- Corollary B.2. The given degreewise linear equivalences and their
inverses commute with the differentials, in the complementary grading. -/
theorem complexIso :
    (∀ p x, X.d p (Y.vartheta p x) = Y.vartheta (p+1) (Y.boundary p x)) ∧
    (∀ p f, Y.boundary p ((Y.vartheta p).symm f) = (Y.vartheta (p+1)).symm (X.d p f)) := by
  refine ⟨Y.map_boundary, fun p f => ?_⟩
  apply (Y.vartheta (p+1)).injective
  rw [← map_boundary, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

def intersection (p : ℤ) (x : Y.Col p) (c : X.Col p) : R := Y.vartheta p x ⬝ᵥ c

theorem intersection_stokes (p : ℤ) (x : Y.Col p) (c : X.Col (p+1)) :
    Y.intersection (p+1) (Y.boundary p x) c = Y.intersection p x (X.boundary p c) := by
  unfold intersection
  rw [← map_boundary, X.stokes]

end Dual
end
end PolymerGas
