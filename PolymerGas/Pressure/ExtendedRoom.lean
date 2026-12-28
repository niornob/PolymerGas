import PolymerGas.Activity.Region

/-! The strict field bound permits one enlargement without changing the block count. -/

namespace PolymerGas.Pressure
open Activity
noncomputable section

theorem extended_room {N D P : ℕ} [NeZero N] {ε A β s : ℝ} (h : Extended N D P ε A β s) :
    ∃ r : ℝ, s < r ∧ Extended N D P ε A β r := by
  let c := 1 + (N:ℝ) * ε / budget N ε ^ (2 * max P (D-P))
  have ht := h.duration_pos
  have ht' : 0 < 2 * duration ε A := by positivity
  have hc : Real.exp (2 * duration ε A * s) < c := by unfold c; linarith [h.field]
  have hp := (Real.exp_pos _).trans hc
  have hs : s < Real.log c / (2 * duration ε A) := by
    rw [lt_div_iff₀ ht',mul_comm]
    exact (Real.lt_log_iff_exp_lt hp).mpr hc
  obtain ⟨r,hr,hr'⟩ := exists_between hs
  refine ⟨r,hr,h.range,h.coupling,h.source.trans hr.le,h.small,h.cold,?_⟩
  rw [lt_div_iff₀ ht',mul_comm] at hr'
  have hu := (Real.lt_log_iff_exp_lt hp).mp hr'
  unfold c at hu
  linarith

end
end PolymerGas.Pressure
