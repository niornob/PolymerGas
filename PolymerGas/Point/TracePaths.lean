import PolymerGas.Point.Layer
import PolymerGas.Point.Path

/-! The time-ordered transfer trace, with all intermediate states eliminated. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (t : ℂ)
    (J : X.cell (0:ℤ) → ℂ) (K : X.cell ((0:ℤ)+1+1) → ℂ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (u : ZMod M → Layer X)

def charge := ∑ i, (u i).1
def xi := ∑ i, exponent (u i).2.1
def nu := ∑ i, exponent (u i).2.2
def shifts (i : ZMod M) := jump X (u i)

omit [NeZero N] in
theorem accumulated : (∑ i, shifts X u i) = xi X u - X.d 0 (charge X u) := by
  simp only [shifts,jump,xi,charge,map_sum,Finset.sum_sub_distrib]

def pathWeight (z : X.Col ((0:ℤ)+1)) :=
  ∏ i, layerWeight X t J K g f (u i) (trajectory (shifts X u) z i)

def pathTerm :=
  if xi X u - X.d 0 (charge X u) = 0 then ∑ z, pathWeight X t J K g f u z else 0

theorem path_trace (M : ℕ) [NeZero M] :
    Matrix.trace ((transfer X 0 t J K g f)^M) =
      ∑ u : ZMod M → Layer X, pathTerm X t J K g f u := by
  rw [Trace.cyclic_power]
  simp_rw [layer_sum]
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pathTerm,← accumulated]
  exact path_sum (shifts X v) (fun i z => layerWeight X t J K g f (v i) z)

end
end PolymerGas.Point
