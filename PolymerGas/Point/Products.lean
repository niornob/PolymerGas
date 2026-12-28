import PolymerGas.Point.Face
import PolymerGas.Point.Trace

/-! Reorder the layer products by vertex, edge and face, leaving a unit-modulus phase. -/

namespace PolymerGas.Point
open Quantum Cubical ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (u : ZMod M → Layer X)
    (σ : X.Col ((0:ℤ)+1+1))

def vertexWeight (β J : ℝ) (n : ZMod M → ZMod N) :=
  (∏ i, Vperp (↑(β/M : ℝ)) J (n i)) / (starBase N β J : ℂ)

def orderingPhase :=
  ∏ i : ZMod M, stdAddChar ((-arc (shifts X u) i) ⬝ᵥ exponent (u i).2.2)

theorem ordering_norm : ‖orderingPhase X u‖ = 1 := by
  simp [orderingPhase,norm_prod,AddChar.norm_apply]

def reference :=
  Complex.exp ((β:ℂ) * (∑ c, K c : ℝ)) * ∏ a, (starBase N β (J a) : ℂ)

def spatialWeight :=
  (∏ c, faceWeight β (K c) (σ c) (fun i => drift X u i c)) *
    (∏ b, edgeWeight β (g b) (f b) (edgeAt X u b)) *
    (∏ a, vertexWeight β (J a) (fun i => (u i).1 a)) * orderingPhase X u

theorem by_edge :
    (∏ b, edgeWeight β (g b) (f b) (edgeAt X u b)) =
    (∏ i, sourceWeight (↑(β/M : ℝ)) g (u i).2.1) *
      ∏ i, sourceWeight (↑(β/M : ℝ)) f (u i).2.2 := by
  simp only [edgeWeight,history,Fintype.prod_sum_type,sources,edgeAt,
    Sum.elim_inl,Sum.elim_inr,Finset.prod_mul_distrib,sourceWeight]
  exact congrArg₂ (· * ·) Finset.prod_comm Finset.prod_comm

omit [NeZero N] in
theorem by_face :
    (∏ c, faceWeight β (K c) (σ c) (fun i => drift X u i c)) =
    (∏ i, ∏ c, Wpar (↑(β/M : ℝ)) (K c) ((σ - drift X u i) c)) /
      Complex.exp ((β:ℂ) * (∑ c, K c : ℝ)) := by
  rw [← Activity.time_product M β K]
  simp only [faceWeight,Gas.magnetic,Activity.slice_zero_factor,Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, ZMod.card,Finset.prod_pow,Pi.sub_apply]
  exact congrArg (· / _) Finset.prod_comm

omit [NeZero N] in
theorem by_vertex :
    (∏ a, vertexWeight β (J a) (fun i => (u i).1 a)) =
    (∏ i, ∏ a, Vperp (↑(β/M : ℝ)) (J a) ((u i).1 a)) /
      ∏ a, (starBase N β (J a) : ℂ) := by
  simp only [vertexWeight,Finset.prod_div_distrib]
  exact congrArg (· / _) Finset.prod_comm

theorem product_ratio :
    spatialWeight X β J K g f u σ =
      localProduct X (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) g f u σ /
        reference X β J K := by
  rw [spatialWeight,by_edge,by_face,by_vertex,reference,localProduct,orderingPhase]
  simp only [Finset.prod_mul_distrib,div_eq_mul_inv,mul_inv]
  ring

end
end PolymerGas.Point
