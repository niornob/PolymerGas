import Mathlib.LinearAlgebra.Matrix.DotProduct
import PolymerGas.Trace.Background
import PolymerGas.Geometry.Product
import PolymerGas.Gas.Closed

/-! Composition of the finite quantum trace with the fixed-class defect sum. -/

namespace PolymerGas
open ZMod Matrix
open scoped Classical
noncomputable section

namespace Gas
variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} (Y : Dual X)

private def atDegree (F : ℤ → Type) (f : ∀ k, F (k+1)) (p : ℤ) : F p :=
  (sub_add_cancel p 1) ▸ f (p-1)

private theorem atDegree_add (F : ℤ → Type) (f : ∀ k, F (k+1)) (p : ℤ) :
    atDegree F f (p+1) = f p := by
  have h (k : ℤ) (hk : k = p) (e : k+1 = p+1) : (e ▸ f k : F (p+1)) = f p := by
    subst k
    rfl
  exact h (p+1-1) (by omega) (sub_add_cancel (p+1) 1)

/-- Index the sum by the field degree instead of the incoming differential. -/
def closedSum (p : ℤ) : Y.Col (p+1) → X.Col p → (X.cell (p+1) → ZMod N → ℂ) →
    (X.cell p → ZMod N → ℂ) → ℂ :=
  atDegree (fun k => Y.Col (k+1) → X.Col k → (X.cell (k+1) → ZMod N → ℂ) →
    (X.cell k → ZMod N → ℂ) → ℂ)
    (fun k q r W V =>
      ∑ m : magneticClass Y k q, ∑ e : electricClass X k r,
        wtM W (Y.vartheta (k+1+1) m.val) * wtE V e.val *
          stdAddChar (-((Y.intersections k).canonical (magneticDiff Y k q m)
            (electricDiff X k r e)))) p

theorem closed_at (p : ℤ) (q : Y.Col (p+1)) (r : X.Col p)
    (W : X.cell (p+1) → ZMod N → ℂ) (V : X.cell p → ZMod N → ℂ)
    (hw : ∀ c, W c 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    partition (X.d p) W V (Y.vartheta (p+1) q) r /
      (prefactor W V * (Nat.card (LinearMap.ker (X.d p)) : ℂ)) = closedSum Y p q r W V := by
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, p = k+1 := ⟨p-1, (sub_add_cancel p 1).symm⟩
  rw [closedSum, atDegree_add]
  exact closed Y k q r W V hw hv

end Gas

namespace Spacetime

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) (M : ℕ) [NeZero M]

theorem product_electric (ν : X.Col (p+1+1)) (α : X.Col (p+1))
    (hν : X.boundary (p+1) ν = 0) (hα : X.boundary p α = 0) :
    (product X M).boundary p (electric X (p+1) M ν α) = 0 := by
  apply dotProduct_eq_zero
  intro φ
  rw [dotProduct_comm, ← Cellular.stokes, product_d]
  exact electric_cycle X p M ν α hν hα φ

theorem product_magnetic (Y : Dual X) (μ : Y.Col (p+1)) (ρ : Y.Col (p+1+1))
    (hμ : Y.boundary (p+1) μ = 0) (hρ : Y.boundary (p+1+1) ρ = 0) :
    (productDual X M).boundary (p+1)
      (magnetic X p M (Y.vartheta (p+1) μ) (Y.vartheta (p+1+1) ρ)) = 0 := by
  apply ((productDual X M).vartheta (p+1+1)).injective
  rw [← Dual.map_boundary, product_vartheta, product_d, map_zero]
  exact magnetic_cycle X p M Y μ ρ hμ hρ

end Spacetime

namespace Trace
open Quantum Spacetime

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} (p M : ℕ) [NeZero M]
  (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)
  (g h : X.cell (p+1) → ZMod N → ℂ) (Y : Dual X)

/-- The normalized background trace with the original operator order,
expressed as the closed sum of Proposition 3.2. -/
theorem background_closed (ν : X.Col (p+1)) (μ : Y.Col (p+1)) (α : X.Col p)
    (ρ : Y.Col (p+1+1)) (β : ℝ)
    (hw : ∀ c, W X p M (β / (M : ℂ)) K g c 0 ≠ 0)
    (hv : ∀ i, Fourier.transform N (V X p M (β / (M : ℂ)) J h i) 0 ≠ 0) :
    let dt : ℂ := β / (M : ℂ)
    let b := Y.vartheta (p+1+1) ρ
    let Z := NormedSpace.exp ((-dt) • Hz X p K h)
    let F := NormedSpace.exp ((-dt) • Hx X p J g)
    let B := Um X p dt K b
    let A := Ue X p dt J α
    let w := W X p M dt K g
    let v := V X p M dt J h
    Matrix.trace (wilson X p ν * B * Z * thooft p Y μ * A * F * (B * Z * A * F) ^ (M-1)) /
      (Gas.prefactor w v * (Nat.card (LinearMap.ker ((product X M).d p)) : ℂ)) =
      Gas.closedSum (productDual X M) p (magnetic X p M (Y.vartheta (p+1) μ) b)
        (electric X p M ν α) w v := by
  intro dt b Z F B A w v
  have ht := background p M J K g h Y ν μ α ρ β
  rw [← Gas.closed_at _ _ _ _ _ _ hw hv]
  congr 1
  refine ht.trans ?_
  unfold Gas.partition
  simp_rw [product_d, product_vartheta]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp

end Trace
end
end PolymerGas
