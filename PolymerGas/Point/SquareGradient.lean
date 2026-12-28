import PolymerGas.Point.GridPair
import PolymerGas.Point.Profile
import PolymerGas.Cubical.Vertices

/-! On the square torus the face boundary is a vertex gradient on the dual lattice, up to link orientation. -/

namespace PolymerGas.Point
open Cubical Duality
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L]
local notation "R" => ZMod N
local notation "T" => torus R 2 L
local notation "Y" => dualGrid R 2 L

def dualCenter (N L : ℕ) [NeZero L] : Vtx 2 L ≃ Tile 2 L :=
  (gridCell (ZMod N) 2 L 0).trans (gridPair N 2 L 0 0 rfl).upper.symm

def dualLink (N L : ℕ) [NeZero L] : Link 2 L ≃ Link 2 L :=
  (gridCell (ZMod N) 2 L (0+1)).trans (gridPair N 2 L 0 0 rfl).middle.symm

theorem dual_gradient (m : Tile 2 L → ZMod N) (b : Link 2 L) :
    (T).d 0 (m ∘ dualCenter N L) b =
      orientation R b.val.2 * (T).boundary (0+1) m (dualLink N L b) := by
  let P := gridPair N 2 L 0 0 rfl
  let w : (Y).Col 0 := m ∘ P.upper.symm
  have he : m ∘ dualCenter N L = unsign R 0 w := by
    funext a
    have ha : a.val.2 = ∅ := Finset.card_eq_zero.mp (by have := a.property; omega)
    rw [unsign,ha,orientation,Finset.prod_empty,one_mul]
    rfl
  rw [he,unsign_d]
  congr 1
  have hm : gridCell R 2 L (0+1) b = P.middle (dualLink N L b) :=
    (P.middle.apply_symm_apply _).symm
  rw [hm,Cellular.d_apply,Cellular.boundary_apply]
  symm
  apply Fintype.sum_equiv P.upper
  intro c
  exact congrArg₂ (· * ·) (P.upper_inc (dualLink N L b) c)
    (congrArg m (P.upper.symm_apply_apply c).symm)

theorem dual_endpoints (m : Tile 2 L → ZMod N) (b : Link 2 L)
    (h : (T).boundary (0+1) m (dualLink N L b) = 0)
    (a z : Vtx 2 L) (ha : IsFace a.val b.val) (hz : IsFace z.val b.val) :
    m (dualCenter N L a) = m (dualCenter N L z) := by
  apply equal_endpoints (m ∘ dualCenter N L) b _ a z ha hz
  rw [dual_gradient,h,mul_zero]

end
end PolymerGas.Point
