import PolymerGas.Activity.Horizontal
import PolymerGas.Activity.Region
import PolymerGas.Cluster.Correction

/-! A single horizontal zero mode costs at most three times the step times the field bound. -/

namespace PolymerGas.Activity
open Quantum Gas
open scoped Classical
noncomputable section



theorem threshold_half (d : ℕ) : threshold d ≤ 1 / 2 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hc : 1 ≤ (6 : ℝ)^d := one_le_pow₀ (by norm_num)
  have ha : 1 ≤ (2 : ℝ)^(d+1) * Real.exp 1 ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ he)
  have hb : (2 : ℝ) ≤ 8*2^d*12^(d+1) + 3*Real.exp 1*6^d := by
    have hz : (0 : ℝ) ≤ 8*2^d*12^(d+1) := by positivity
    nlinarith [one_le_mul_of_one_le_of_one_le he hc]
  exact one_div_le_one_div_of_le (by norm_num)
    (hb.trans (le_mul_of_one_le_left (by positivity) ha))

theorem Extended.step_half {N d P : ℕ} [NeZero N] {ε J β s t : ℝ}
    (hr : Extended N d P ε J β s) (ht : t ≤ 2 * duration ε J) :
    Real.exp (t*s) - 1 ≤ 1/2 := by
  have h := hr.per_site (Nat.zero_le _)
  rw [Nat.mul_zero, pow_zero, mul_one] at h
  exact (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hr.source))
    le_rfl).trans (h.le.trans (hr.small.2.trans (threshold_half d)))

theorem exp_linear {x : ℝ} (hx : 0 ≤ x) (h : Real.exp x - 1 ≤ 1 / 2) :
    2 * (Real.exp x - 1) ≤ 3 * x := by
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  nlinarith [mul_le_mul_of_nonneg_right h hx]

def zeroMode {N : ℕ} [NeZero N] (t : ℝ) (g : ZMod N → ℂ) := coeff (Vpar t g) 0

theorem mode_log {N : ℕ} [NeZero N] (g : ZMod N → ℂ) {t s : ℝ} (ht : 0 ≤ t)
    (hg : ∑ j, ‖g j‖ ≤ s) (hq : Real.exp (t*s) - 1 ≤ 1/2) :
    let r := zeroMode t g - 1
    HasSum (Cluster.logTerm r) (Complex.log (zeroMode t g)) ∧
    Summable (fun n => ‖Cluster.logTerm r n‖) ∧
    ‖Complex.log (zeroMode t g)‖ ≤ 3 * (t*s) ∧
    Complex.exp (Complex.log (zeroMode t g)) = zeroMode t g := by
  have h := horizontal_error g t
  rw [Complex.norm_real,Real.norm_of_nonneg ht] at h
  have hr : ‖zeroMode t g - 1‖ ≤ Real.exp (t*s) - 1 :=
    (le_add_of_nonneg_right (by positivity)).trans (h.trans
      (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg ht)) le_rfl))
  have hl := Cluster.large_log (hr.trans hq)
  rw [add_sub_cancel] at hl
  have hs : 0 ≤ s := le_trans (by positivity) hg
  exact ⟨hl.1,hl.2.1,hl.2.2.1.trans ((mul_le_mul_of_nonneg_left hr (by norm_num)).trans
    (exp_linear (mul_nonneg ht hs) hq)),hl.2.2.2⟩

end
end PolymerGas.Activity
