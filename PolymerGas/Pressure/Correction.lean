import PolymerGas.Pressure.LogLift

/-! Continuity of the correction to a continuous small-gas logarithm. -/

namespace PolymerGas.Pressure
noncomputable section

theorem corrected_continuous {E : Type} [TopologicalSpace E] {U : Set E}
    {F A H R : E → ℂ} (hf : ContinuousOn F U) (ha : ContinuousOn A U) (hh : ContinuousOn H U)
    (hr : ∀ s ∈ U, ‖R s‖ ≤ 1/2)
    (he : ∀ s ∈ U, Complex.exp (A s + (H s + Complex.log (1 + R s))) = F s) :
    ContinuousOn (fun s => A s + (H s + Complex.log (1 + R s))) U := by
  have hm (s) (hs : s ∈ U) : 1 + R s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one ((hr s hs).trans_lt (by norm_num))
  have hc : ContinuousOn (fun s => 1 + R s) U := by
    refine (hf.div (ha.add hh).cexp (fun _ _ => Complex.exp_ne_zero _)).congr ?_
    intro s hs
    change 1 + R s = F s / Complex.exp (A s + H s)
    rw [← he s hs,← add_assoc,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (hm s hs)),
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  exact ha.add (hh.add (hc.clog hm))

end
end PolymerGas.Pressure
