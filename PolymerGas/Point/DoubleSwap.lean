import PolymerGas.Point.DriftSwap

/-! A simultaneous exchange of the star, link and plaquette histories preserves the product of local weights. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (x y : Field X) (u v : ZMod M → Layer X) (p q : FacePowers X M)

theorem pair_factors (a b c d e f g h i j : ℂ) :
    a*b*c*d*e * (f*g*h*i*j) = (a*f)*(b*g)*(c*h)*(d*i)*(e*j) := by ring

theorem double_swap {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y)
    (hu : Fits X x u) (hv : Fits X y v) :
    doubleWeightLocal X β J K g f u p * doubleWeightLocal X β J K g f v q =
    doubleWeightLocal X β J K g f (mix X x u v) (faceMix X x p q) *
      doubleWeightLocal X β J K g f (mix X x v u) (faceMix X x q p) := by
  simp only [doubleWeightLocal,ordering_all,drift_all]
  rw [pair_factors,pair_factors (∏ a, vertexWeight β (J a) (starAt X (mix X x u v) a))]
  simp only [← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    ?_ ?_) ?_) ?_) ?_
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [mix_stars,mix_stars]
    split
    · rfl
    · exact mul_comm _ _
  · refine Finset.prod_congr rfl fun b _ => ?_
    rw [mix_edges,mix_edges]
    split
    · rfl
    · exact mul_comm _ _
  · refine Finset.prod_congr rfl fun c _ => ?_
    have hf (r s : FacePowers X M) : faceAt X (faceMix X x r s) c =
        if faceRegion X x c then faceAt X r c else faceAt X s c := by
      funext i
      by_cases hr : faceRegion X x c <;> simp [faceAt,faceMix,hr]
    rw [hf,hf]
    split
    · rfl
    · exact mul_comm _ _
  · exact Finset.prod_congr rfl fun b _ => swap_phase X x y u v hG ha hu hv b
  · exact Finset.prod_congr rfl fun b _ => drift_swap X x y u v p q hG ha hu hv b

end
end PolymerGas.Point
