import PolymerGas.Point.DoubleGrouped
import PolymerGas.Point.QuietReal

/-! With zero sources, only histories with empty edges contribute. Both ordering phases then equal one. -/

namespace PolymerGas.Point
open Gas Quantum ComplexConjugate
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)

theorem double_local_real (u : ZMod M → Layer X) (p : FacePowers X M) :
    conj (doubleWeightLocal X β J K 0 0 u p) = doubleWeightLocal X β J K 0 0 u p := by
  by_cases h : ∀ b, edgeAt X u b = emptyHistory (Slots M) N
  · have he (b) : edgeWeight β (0 : ZMod N → ℂ) 0 (edgeAt X u b) = 1 := by
      rw [h]
      simp [edgeWeight,history,emptyHistory,amplitude]
    have ha : active X u = ∅ := by ext b; rw [mem_active,h]; simp
    simp only [doubleWeightLocal,drift_edges,ordering_edges,ha,Finset.prod_empty,Pi.zero_apply,
      he,Finset.prod_const_one,mul_one,vertexWeight,map_mul,map_prod,map_div₀,Complex.conj_ofReal]
    simp [Vperp,Activity.delta_conj,← Complex.exp_conj]
  · obtain ⟨b,hb⟩ := not_forall.mp h
    have hz : (∏ c, edgeWeight β (0 : ZMod N → ℂ) 0 (edgeAt X u c)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) (edge_zero_source β hb)
    simp only [doubleWeightLocal,Pi.zero_apply,hz,mul_zero,zero_mul,map_zero]

theorem double_grouped_real (l : X.Col 0) (E : Finset (X.cell ((0:ℤ)+1)))
    (m : X.Col ((0:ℤ)+1+1)) (M : ℕ) [NeZero M] :
    conj (doubleGrouped X β J K 0 0 l E m M) = doubleGrouped X β J K 0 0 l E m M := by
  rw [doubleGrouped,map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold doubleFixed
  split
  · exact double_local_real X β J K u p
  · exact map_zero _

end
end PolymerGas.Point
