import PolymerGas.Point.TracePaths
import PolymerGas.Point.Fiber

/-! The stars drop out of the syndrome drift. The initial state contributes a single character. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix Cubical
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (t : ℂ)
    (J : X.cell (0:ℤ) → ℂ) (K : X.cell ((0:ℤ)+1+1) → ℂ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (u : ZMod M → Layer X)

def drift (i : ZMod M) :=
  X.d ((0:ℤ)+1) (arc (fun j => exponent (u j).2.1) i)

omit [NeZero M] [NeZero N] in
theorem syndrome_step (z : X.Col ((0:ℤ)+1)) (i : ZMod M) :
    X.d ((0:ℤ)+1) (trajectory (shifts X u) z i) =
      X.d ((0:ℤ)+1) z - drift X u i := by
  simp only [trajectory,drift,arc,shifts,jump,map_sub,map_sum,X.d_d,sub_zero]

def localProduct (σ : X.Col ((0:ℤ)+1+1)) :=
  ∏ i : ZMod M,
    (∏ c, Wpar t (K c) ((σ - drift X u i) c)) *
    (sourceWeight t f (u i).2.2 * stdAddChar ((-arc (shifts X u) i) ⬝ᵥ exponent (u i).2.2)) *
    ((∏ a, Vperp t (J a) ((u i).1 a)) * sourceWeight t g (u i).2.1)

theorem path_factor (z : X.Col ((0:ℤ)+1)) :
    pathWeight X t J K g f u z =
      localProduct X t J K g f u (X.d ((0:ℤ)+1) z) * stdAddChar (z ⬝ᵥ nu X u) := by
  rw [localProduct,nu,dotProduct_sum,Gas.char_sum,← Finset.prod_mul_distrib,pathWeight]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [layerWeight,syndrome_step,trajectory,sub_eq_add_neg z,add_dotProduct,AddChar.map_add_eq_mul]
  ring

end
end PolymerGas.Point
