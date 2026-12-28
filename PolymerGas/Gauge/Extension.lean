import PolymerGas.Gauge.OpenBoundary
import PolymerGas.Geometry.HomLift

/-! Extend open plaquette chains by zero. The open complex has the
entire lower skeleton and no cells above the plaquettes. -/
namespace PolymerGas.Gauge
open Matrix
open scoped Classical
noncomputable section

variable {N : ℕ} (X : Cellular (ZMod N)) (p : ℕ) (y : OpenSet X p)

def extend : (OpenCells X p y → ZMod N) →ₗ[ZMod N] X.Col (p+1+1) where
  toFun v i := if h : y i = true then v ⟨i,h⟩ else 0
  map_add' v w := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' r v := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

theorem extend_at (v : OpenCells X p y → ZMod N) (i : OpenCells X p y) :
    extend X p y v i.val = v i := by
  simp [extend, i.property]

theorem extend_zero (v : OpenCells X p y → ZMod N) (i : X.cell (p+1+1)) (h : y i ≠ true) :
    extend X p y v i = 0 := by
  simp [extend, h]

theorem extend_injective : Function.Injective (extend X p y) := by
  intro u v h
  funext i
  rw [← extend_at X p y u i, h, extend_at]

theorem extend_dot (z : X.Col (p+1+1)) (v : OpenCells X p y → ZMod N) :
    extend X p y v ⬝ᵥ z = v ⬝ᵥ (fun i => z i.val) := by
  have he (i : X.cell (p+1+1)) :
      extend X p y v i * z i = if y i = true then extend X p y v i * z i else 0 := by
    split
    · rfl
    · next h => rw [extend_zero X p y v i h, zero_mul]
  unfold dotProduct
  conv_lhs => arg 2; ext i; rw [he i]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun i => y i = true) (by simp)]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * z i.val) (extend_at X p y v i)

theorem extend_boundary (v : OpenCells X p y → ZMod N) :
    X.boundary (p+1) (extend X p y v) = openBoundary X p y v := by
  funext i
  change X.bd (p+1) i ⬝ᵥ extend X p y v = (fun j : OpenCells X p y => X.bd (p+1) i j.val) ⬝ᵥ v
  rw [dotProduct_comm, extend_dot, dotProduct_comm]

theorem open_square (v : OpenCells X p y → ZMod N) :
    X.boundary p (openBoundary X p y v) = 0 := by
  rw [← extend_boundary, X.boundary_boundary]

def skeleton : Presentation (ZMod N) where
  Fill := OpenCells X p y → ZMod N
  Cycle := LinearMap.ker (X.boundary p)
  bd := (openBoundary X p y).codRestrict _ (open_square X p y)

def inclusion : LinearMap.ker (openBoundary X p y) →ₗ[ZMod N] (X.presentation (p+1)).H :=
  (X.presentation (p+1)).proj.comp
    (((extend X p y).comp (LinearMap.ker (openBoundary X p y)).subtype).codRestrict
      (LinearMap.ker (X.boundary (p+1))) fun v => by
        change X.boundary (p+1) (extend X p y v.val) = 0
        rw [extend_boundary]
        exact v.property)

def image := LinearMap.range (inclusion X p y)

end
end PolymerGas.Gauge
