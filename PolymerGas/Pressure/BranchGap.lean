import PolymerGas.Cluster.Correction
import Mathlib.Analysis.Complex.CoveringMap

/-! A small relative change of trace fixes the difference of the continuous logarithms
on a connected set once the branch at one point is real. -/

namespace PolymerGas.Pressure
noncomputable section

variable {E : Type} [TopologicalSpace E] {U : Set E} {o : E}

theorem branch_near_one {D : E → ℂ} (hu : IsPreconnected U) (ho : o ∈ U)
    (hd : ContinuousOn D U) (h0 : (D o).im = 0)
    (hs : ∀ s ∈ U, ‖Complex.exp (D s) - 1‖ ≤ 1/2) :
    ∀ s ∈ U, ‖D s‖ ≤ 2 * ‖Complex.exp (D s) - 1‖ := by
  have hc : ContinuousOn (fun s => Complex.log (Complex.exp (D s))) U := by
    apply hd.cexp.clog
    intro s h
    simpa only [add_sub_cancel] using
      Complex.mem_slitPlane_of_norm_lt_one ((hs s h).trans_lt (by norm_num))
  have he : U.EqOn D (fun s => Complex.log (Complex.exp (D s))) := by
    refine Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hu hd hc ?_ ho ?_
    · intro s _
      exact Subtype.ext (Complex.exp_log (Complex.exp_ne_zero (D s))).symm
    · exact (Complex.log_exp (by rw [h0]; exact neg_lt_zero.mpr Real.pi_pos)
        (by rw [h0]; exact Real.pi_pos.le)).symm
  intro s h
  have hb := (Cluster.large_log (hs s h)).2.2.1
  have hx : D s = Complex.log (Complex.exp (D s)) := he h
  rwa [add_sub_cancel,← hx] at hb

theorem log_gap {P Q : E → ℂ} {a : ℝ} (ha : 0 < a) (hu : IsPreconnected U) (ho : o ∈ U)
    (hp : ContinuousOn P U) (hq : ContinuousOn Q U) (hp₀ : (P o).im = 0) (hq₀ : (Q o).im = 0)
    (hl : ∀ s ∈ U, a ≤ ‖Complex.exp (Q s)‖)
    (hs : ∀ s ∈ U, ‖Complex.exp (P s) - Complex.exp (Q s)‖ ≤ a/2) :
    ∀ s ∈ U, ‖P s - Q s‖ ≤ 2 * (‖Complex.exp (P s) - Complex.exp (Q s)‖ / a) := by
  have he (s) (h : s ∈ U) :
      ‖Complex.exp (P s - Q s) - 1‖ ≤ ‖Complex.exp (P s) - Complex.exp (Q s)‖ / a := by
    rw [Complex.exp_sub,div_sub_one (Complex.exp_ne_zero _),norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ha (hl s h)
  have hc := branch_near_one hu ho (hp.sub hq) (by simp [hp₀,hq₀])
    (fun s h => (he s h).trans ((div_le_iff₀ ha).mpr (by linarith [hs s h])))
  intro s h
  exact (hc s h).trans (mul_le_mul_of_nonneg_left (he s h) (by norm_num))

end
end PolymerGas.Pressure
