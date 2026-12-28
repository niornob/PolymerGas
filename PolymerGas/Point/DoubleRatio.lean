import PolymerGas.Point.DoubleTrace
import PolymerGas.Point.FaceBudget

/-! Both kinds of centers contribute one reference factor per site in the double expansion. -/

namespace PolymerGas.Point
open Quantum ZMod Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (u : ZMod M → Layer X) (v : FacePowers X M)

def centerFactor :=
  (∏ a, (starBase N β (J a) : ℂ)) * ∏ c, (starBase N β (K c) : ℂ)

def doubleFactor := stateCount X * centerFactor X β J K

def doubleWeightLocal :=
  (∏ a, vertexWeight β (J a) (starAt X u a)) *
    (∏ b, edgeWeight β (g b) (f b) (edgeAt X u b)) *
    (∏ c, vertexWeight β (K c) (faceAt X v c)) * orderingPhase X u * driftPhase X u v

theorem double_factor_ne (hb : 0 ≤ β) (hj : ∀ a, 0 ≤ J a) (hk : ∀ c, 0 ≤ K c) :
    doubleFactor X β J K ≠ 0 :=
  mul_ne_zero (state_count_ne X) (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun a _ => Complex.ofReal_ne_zero.mpr (base_pos hb (hj a)).ne')
    (Finset.prod_ne_zero_iff.mpr fun c _ => Complex.ofReal_ne_zero.mpr (base_pos hb (hk c)).ne'))

omit [NeZero N] in
theorem by_plaquette :
    (∏ c, vertexWeight β (K c) (faceAt X v c)) =
      faceProduct X (↑(β/M : ℝ)) (fun c => K c) v / ∏ c, (starBase N β (K c) : ℂ) := by
  simp only [vertexWeight,faceAt,Finset.prod_div_distrib,faceProduct]
  exact congrArg (· / _) Finset.prod_comm

theorem double_ratio :
    doubleWeightLocal X β J K g f u v =
      doubleWeightRaw X (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) g f u v /
        centerFactor X β J K := by
  rw [doubleWeightLocal,by_plaquette,by_edge,show starAt X u = (fun a i => (u i).1 a) from rfl,
    by_vertex,centerFactor,doubleWeightRaw,bareLayers,orderingPhase,faceProduct]
  simp only [Finset.prod_mul_distrib,div_eq_mul_inv,mul_inv]
  ring

theorem normalized_double_trace (M : ℕ) [NeZero M] :
    Matrix.trace ((transfer X 0 (↑(β/M : ℝ)) (fun a => J a) (fun c => K c) g f)^M) /
      doubleFactor X β J K =
    ∑ u : ZMod M → Layer X, ∑ v : FacePowers X M,
      if Balanced X u v then doubleWeightLocal X β J K g f u v else 0 := by
  rw [double_trace,doubleFactor,mul_div_mul_left _ _ (state_count_ne X),Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [double_ratio]
  split <;> simp

end
end PolymerGas.Point
