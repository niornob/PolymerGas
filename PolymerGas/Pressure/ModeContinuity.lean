import PolymerGas.Pressure.ModeAnalytic
import PolymerGas.Activity.SourceLog
import PolymerGas.Activity.Horizontal

/-! The shared zero mode of the two source weights lies in the slit plane on each allowed slice. -/

namespace PolymerGas.Pressure
open Activity Gas Quantum Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I] (side : Mode N → Mode N ⊕ Mode N)
    (t : ℝ) (i : I)

theorem coeff_continuous (x : ZMod N) :
    Continuous (fun s : Sources N I => coeff (Vpar t (readMode side s i)) x) := by
  simp only [Gas.coeff,Fourier.transform_apply,Vpar]
  exact (continuous_const.mul (continuous_finset_sum _ (fun j _ => continuous_const.mul
    ((source_polynomial side i j).const_mul (t:ℂ)).cexp.continuous))).div_const _

omit [Fintype I] in
theorem zero_mem {r : ℝ} (ht : 0 ≤ t) (hq : Real.exp (t*r) - 1 ≤ 1/2)
    (s : Sources N I) (hs : ∑ j, ‖readMode side s i j‖ ≤ r) :
    zeroMode t (readMode side s i) ∈ Complex.slitPlane := by
  have he := horizontal_error (readMode side s i) t
  rw [Complex.norm_real,Real.norm_of_nonneg ht] at he
  have h : ‖zeroMode t (readMode side s i) - 1‖ ≤ Real.exp (t*r) - 1 :=
    (le_add_of_nonneg_right (by positivity)).trans (he.trans
      (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs ht)) le_rfl))
  simpa only [add_sub_cancel] using
    Complex.mem_slitPlane_of_norm_lt_one ((h.trans hq).trans_lt (by norm_num))

variable {r : ℝ} {U : Set (Sources N I)}

theorem ratio_continuous (ht : 0 ≤ t) (hq : Real.exp (t*r) - 1 ≤ 1/2)
    (hs : ∀ s ∈ U, ∑ j, ‖readMode side s i j‖ ≤ r) (x : ZMod N) :
    ContinuousOn (fun s => electric (Vpar t (readMode side s i)) x) U := by
  simp only [← coeff_ratio]
  exact (coeff_continuous side t i x).continuousOn.div (coeff_continuous side t i 0).continuousOn
    (fun s h => Complex.slitPlane_ne_zero (zero_mem side t i ht hq s (hs s h)))

theorem field_continuous (M : ℕ) {β : ℝ} (hb : 0 ≤ β) (hq : Real.exp ((β/M)*r) - 1 ≤ 1/2)
    (hs : ∀ s ∈ U, ∀ b, ∑ j, ‖readMode side s b j‖ ≤ r) :
    ContinuousOn (fun s => fieldLog M β (readMode side s)) U := by
  unfold fieldLog
  apply continuousOn_finset_sum
  intro b _
  exact continuousOn_const.mul ((coeff_continuous side (β/M) b 0).continuousOn.clog
    (fun s h => zero_mem side _ b (by positivity) hq s (hs s h b)))

end
end PolymerGas.Pressure
