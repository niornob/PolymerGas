import PolymerGas.Point.PathFactor
import PolymerGas.Point.Group
import PolymerGas.Point.Ratio

/-! Exact point-charge expansion before taking connected components. Both constraints are on the total powers. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (t : ℂ)
    (J : X.cell (0:ℤ) → ℂ) (K : X.cell ((0:ℤ)+1+1) → ℂ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (u : ZMod M → Layer X)

def characterFactor (σ : X.Col ((0:ℤ)+1+1)) :=
  fiberTrace X 0 σ (xi X u) (nu X u) (charge X u)

theorem path_syndromes :
    pathTerm X t J K g f u =
      (Nat.card (LinearMap.ker (X.d ((0:ℤ)+1))) : ℂ) *
        ∑ σ, localProduct X t J K g f u σ * characterFactor X u σ := by
  unfold characterFactor
  rw [syndrome_sum,pathTerm]
  simp_rw [path_factor]

theorem point_trace (M : ℕ) [NeZero M] :
    Matrix.trace ((transfer X 0 t J K g f)^M) =
      (Nat.card (LinearMap.ker (X.d ((0:ℤ)+1))) : ℂ) *
      ∑ u : ZMod M → Layer X, ∑ σ, localProduct X t J K g f u σ * characterFactor X u σ := by
  rw [path_trace,Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => path_syndromes X t J K g f v

theorem point_phase (σ : X.Col ((0:ℤ)+1+1)) (hσ : σ ∈ LinearMap.range (X.d ((0:ℤ)+1)))
    (hξ : xi X u = X.d 0 (charge X u)) (F : X.Col ((0:ℤ)+1+1)) (hF : X.boundary (0+1) F = nu X u) :
    characterFactor X u σ = stdAddChar (σ ⬝ᵥ F) :=
  fiber_filling X 0 σ _ _ _ hσ (sub_eq_zero.mpr hξ) F hF

theorem point_obstruction (σ : X.Col ((0:ℤ)+1+1))
    (h : σ ∉ LinearMap.range (X.d ((0:ℤ)+1)) ∨ xi X u ≠ X.d 0 (charge X u) ∨
      nu X u ∉ LinearMap.range (X.boundary (0+1))) :
    characterFactor X u σ = 0 := by
  rcases h with h | h
  · exact fiber_empty X 0 _ _ _ σ h
  · exact fiber_vanish X 0 σ _ _ _ (h.imp_left (fun hn => sub_ne_zero.mpr hn))

end
end PolymerGas.Point
