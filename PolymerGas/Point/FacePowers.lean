import PolymerGas.Point.Products
import PolymerGas.Gas.Affine

/-! Expand all plaquette factors before summing the initial state. The negative character fixes the boundary convention. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N))

abbrev FacePowers (M : ℕ) := ZMod M → X.Col ((0:ℤ)+1+1)

def faceCharge (v : FacePowers X M) := ∑ i, v i

def faceProduct (t : ℂ) (K : X.cell ((0:ℤ)+1+1) → ℂ) (v : FacePowers X M) :=
  ∏ i, ∏ c, Vperp t (K c) (v i c)

def driftPhase (u : ZMod M → Layer X) (v : FacePowers X M) :=
  ∏ i, stdAddChar (drift X u i ⬝ᵥ v i)

theorem face_fourier {I : Type} [Fintype I] [DecidableEq I] (t : ℂ) (K : I → ℂ)
    (z y : I → ZMod N) :
    (∏ c, Wpar t (K c) ((z-y) c)) =
    ∑ n : I → ZMod N, (∏ c, Vperp t (K c) (n c)) *
      stdAddChar (y ⬝ᵥ n) * stdAddChar (-(z ⬝ᵥ n)) := by
  have he : (∏ c, Wpar t (K c) ((z-y) c)) =
      ∏ c, Wpar t (K c) ((y-z) c) := by
    refine Finset.prod_congr rfl fun c _ => ?_
    simp only [Wpar,delta,Pi.sub_apply,sub_eq_zero]
    by_cases h : z c = y c
    · rw [if_pos h,if_pos h.symm]
    · rw [if_neg h,if_neg (Ne.symm h)]
  rw [he,star_factor]
  exact Finset.sum_congr rfl fun n _ => by
    rw [sub_dotProduct,sub_eq_add_neg,AddChar.map_add_eq_mul,mul_assoc]

theorem face_fourier_time (t : ℂ) (K : X.cell ((0:ℤ)+1+1) → ℂ)
    (u : ZMod M → Layer X) (σ : X.Col ((0:ℤ)+1+1)) :
    (∏ i, ∏ c, Wpar t (K c) ((σ - drift X u i) c)) =
    ∑ v : FacePowers X M, faceProduct X t K v * driftPhase X u v *
      stdAddChar (-(σ ⬝ᵥ faceCharge X v)) := by
  simp_rw [face_fourier]
  rw [Fintype.prod_sum (fun i n => (∏ c, Vperp t (K c) (n c)) *
    stdAddChar (drift X u i ⬝ᵥ n) * stdAddChar (-(σ ⬝ᵥ n)))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,faceCharge,dotProduct_sum,
    ← Finset.sum_neg_distrib,Gas.char_sum]
  rfl

end
end PolymerGas.Point
