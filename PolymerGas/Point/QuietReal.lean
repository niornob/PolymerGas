import PolymerGas.Point.QuietSources

/-! With no insertions all ordering phases disappear and the remaining history factors are real. -/

namespace PolymerGas.Point
open Gas Cubical Quantum ComplexConjugate
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (β : ℝ)
    (J : X.cell (0:ℤ) → ℝ) (K : X.cell ((0:ℤ)+1+1) → ℝ)

theorem quiet_real (u : ZMod M → Layer X) (σ : X.Col (0+1+1))
    (h : ∀ b, edgeAt X u b = emptyHistory (Slots M) N) :
    conj (spatialWeight X β J K 0 0 u σ) = spatialWeight X β J K 0 0 u σ := by
  have hp (b) := phase_empty X u b (h b)
  have he (b) : edgeWeight β (0 : ZMod N → ℂ) 0 (edgeAt X u b) = 1 := by
    rw [h]
    simp [edgeWeight,history,emptyHistory,amplitude]
  simp only [spatialWeight,ordering_all,hp,Pi.zero_apply,he,Finset.prod_const_one,mul_one,
    faceWeight,Gas.magnetic,vertexWeight,map_mul,map_prod,map_div₀,Activity.par_conj,
    Complex.conj_ofReal]
  simp [Vperp,Activity.delta_conj,← Complex.exp_conj]

theorem field_real (M : ℕ) [NeZero M] (x : Field X) :
    conj (fieldWeight X β J K 0 0 M x) = fieldWeight X β J K 0 0 M x := by
  by_cases hz : fieldWeight X β J K 0 0 M x = 0
  · rw [hz,map_zero]
  have hb := zero_source_inactive X β J K M hz
  rw [field_sum,map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split
  · next hf =>
      apply quiet_real
      intro b
      have hh := hf.2 b
      rw [hb] at hh
      exact (suits_zero _).mp hh
  · exact map_zero _

end
end PolymerGas.Point
