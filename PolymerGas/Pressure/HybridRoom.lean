import PolymerGas.Point.Hybrid

namespace PolymerGas.Pressure
open Point
noncomputable section

theorem hybrid_room {N Δ D : ℕ} {β q x s : ℝ} (hb : 0 < β) (hs : 0 ≤ s)
    (h : Hybrid N Δ D q x (Real.exp (β*s)-1)) :
    ∃ r : ℝ, s < r ∧ Hybrid N Δ D q x (Real.exp (β*r)-1) := by
  let c := 1 + sourceLimit N Δ D q x
  have hc : Real.exp (β*s) < c := by
    unfold c
    linarith [h.source.2]
  have hp : 0 < c := (Real.exp_pos _).trans hc
  have he : s < Real.log c / β := by
    rw [lt_div_iff₀ hb, mul_comm]
    exact (Real.lt_log_iff_exp_lt hp).mpr hc
  obtain ⟨r, hr, hr'⟩ := exists_between he
  refine ⟨r, hr, h.dimension, h.degree, h.ratio, h.static, ?_⟩
  refine ⟨?_, ?_⟩
  · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hb.le (hs.trans hr.le)))
  · rw [lt_div_iff₀ hb, mul_comm] at hr'
    have hu := (Real.lt_log_iff_exp_lt hp).mp hr'
    unfold c at hu
    linarith

end
end PolymerGas.Pressure
