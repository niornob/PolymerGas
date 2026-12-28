import PolymerGas.Point.StateAverage
import PolymerGas.Point.PathFourier

/-! After tracing, only the two local equations on each edge remain. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (t : ℂ)
    (J : X.cell (0:ℤ) → ℂ) (K : X.cell ((0:ℤ)+1+1) → ℂ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (u : ZMod M → Layer X)

def Balanced (v : FacePowers X M) :=
  xi X u = X.d 0 (charge X u) ∧ nu X u = X.boundary (0+1) (faceCharge X v)

theorem double_term :
    pathTerm X t J K g f u = stateCount X *
      ∑ v : FacePowers X M, if Balanced X u v then doubleWeightRaw X t J K g f u v else 0 := by
  simp only [pathTerm,sub_eq_zero]
  split
  · next hx =>
      simp_rw [path_fourier]
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum,state_constraint]
      simp only [Balanced,hx,true_and]
      split
      · exact mul_comm _ _
      · simp
  · next hx =>
      rw [Finset.sum_eq_zero (fun v _ => if_neg (fun h : Balanced X u v => hx h.1)),mul_zero]

theorem double_trace (M : ℕ) [NeZero M] :
    Matrix.trace ((transfer X 0 t J K g f)^M) = stateCount X *
      ∑ u : ZMod M → Layer X, ∑ v : FacePowers X M,
        if Balanced X u v then doubleWeightRaw X t J K g f u v else 0 := by
  rw [path_trace,Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => double_term X t J K g f u

end
end PolymerGas.Point
