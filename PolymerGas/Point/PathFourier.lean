import PolymerGas.Point.FacePowers

/-! The initial state enters a doubled history through its remaining clock exponent. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix Cubical
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (t : ℂ)
    (J : X.cell (0:ℤ) → ℂ) (K : X.cell ((0:ℤ)+1+1) → ℂ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (u : ZMod M → Layer X)

def bareLayers :=
  ∏ i : ZMod M,
    (sourceWeight t f (u i).2.2 * stdAddChar ((-arc (shifts X u) i) ⬝ᵥ exponent (u i).2.2)) *
    ((∏ a, Vperp t (J a) ((u i).1 a)) * sourceWeight t g (u i).2.1)

def doubleWeightRaw (v : FacePowers X M) :=
  faceProduct X t K v * driftPhase X u v * bareLayers X t J g f u

theorem path_fourier (z : X.Col ((0:ℤ)+1)) :
    pathWeight X t J K g f u z =
      ∑ v : FacePowers X M, doubleWeightRaw X t J K g f u v *
        (stdAddChar (-(X.d (0+1) z ⬝ᵥ faceCharge X v)) * stdAddChar (z ⬝ᵥ nu X u)) := by
  have he (σ : X.Col ((0:ℤ)+1+1)) :
      localProduct X t J K g f u σ =
      (∏ i, ∏ c, Wpar t (K c) ((σ - drift X u i) c)) * bareLayers X t J g f u := by
    rw [localProduct,bareLayers,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact mul_assoc _ _ _
  rw [path_factor,he,face_fourier_time,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold doubleWeightRaw
  ring

end
end PolymerGas.Point
