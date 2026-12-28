import PolymerGas.Point.SwapFace
import PolymerGas.Point.Match

/-! A weight-preserving exchange on two copies of the history sum separates disjoint components. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)
    (g f : X.cell ((0:ℤ)+1) → ZMod N → ℂ)
    (x y : Field X) (u v : ZMod M → Layer X)

theorem swap_weight {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y)
    (hu : Fits X x u) (hv : Fits X y v) :
    spatialWeight X β J K g f u (flux X x) * spatialWeight X β J K g f v (flux X y) =
      spatialWeight X β J K g f (mix X x u v) (flux X (x+y)) *
        spatialWeight X β J K g f (mix X x v u) (flux X 0) := by
  simp only [spatialWeight,ordering_all]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (a := _ * _ * _) (b := ∏ b, edgePhase X (mix X x u v) b)]
  apply congrArg₂ (· * ·)
  · rw [mul_mul_mul_comm,mul_mul_mul_comm (a := _ * _) (b := ∏ a, vertexWeight β (J a)
        (fun i => (mix X x u v i).1 a))]
    apply congrArg₂ (· * ·)
    · rw [mul_mul_mul_comm,mul_mul_mul_comm (b := ∏ b, edgeWeight β (g b) (f b)
          (edgeAt X (mix X x u v) b))]
      apply congrArg₂ (· * ·)
      · rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun c _ => swap_face X x y u v hG ha hu hv c β (K c)
      · rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [mix_edges,mix_edges]
        split
        · rfl
        · exact mul_comm _ _
    · rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      change _ = vertexWeight β (J a) (starAt X (mix X x u v) a) *
        vertexWeight β (J a) (starAt X (mix X x v u) a)
      rw [mix_stars,mix_stars]
      split
      · rfl
      · exact mul_comm _ _
  · rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun b _ => swap_phase X x y u v hG ha hu hv b

theorem pair_weight {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y) :
    fieldWeight X β J K g f M x * fieldWeight X β J K g f M y =
      fieldWeight X β J K g f M (x+y) * fieldWeight X β J K g f M 0 := by
  let w := fun z (a : ZMod M → Layer X) =>
    if Fits X z a then spatialWeight X β J K g f a (flux X z) else 0
  have he (z t : Field X) : fieldWeight X β J K g f M z * fieldWeight X β J K g f M t =
      ∑ p : (ZMod M → Layer X) × (ZMod M → Layer X), w z p.1 * w t p.2 := by
    rw [field_sum,field_sum,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  rw [he,he]
  refine Fintype.sum_equiv (exchange X x M) _ _ ?_
  rintro ⟨a,b⟩
  change w x a * w y b = w (x+y) (mix X x a b) * w 0 (mix X x b a)
  have hi := fits_mix X x y a b hG ha
  by_cases h : Fits X x a ∧ Fits X y b
  · obtain ⟨h₁,h₂⟩ := hi.mp h
    simp only [w,if_pos h.1,if_pos h.2,if_pos h₁,if_pos h₂]
    exact swap_weight X β J K g f x y a b hG ha h.1 h.2
  · have hn := mt hi.mpr h
    have hz (z t : Field X) (c d : ZMod M → Layer X) (hcd : ¬ (Fits X z c ∧ Fits X t d)) :
        w z c * w t d = 0 := by
      by_cases hc : Fits X z c
      · simp [w,show ¬ Fits X t d from fun hd => hcd ⟨hc,hd⟩]
      · simp [w,hc]
    rw [hz _ _ _ _ h,hz _ _ _ _ hn]

end
end PolymerGas.Point
