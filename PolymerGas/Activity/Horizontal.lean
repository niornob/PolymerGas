import PolymerGas.Activity.Taylor
import PolymerGas.Duality.Raw

/-! Extracting the zero mode costs no factor in the horizontal mass estimate. -/

namespace PolymerGas.Activity
open ZMod Quantum Gas
noncomputable section

variable {N : ℕ} [NeZero N]

theorem normalize_mass (c : ZMod N → ℂ) {q : ℝ} (hq : q < 1)
    (h : ‖c 0 - 1‖ + ∑ j ∈ Finset.univ.erase (0 : ZMod N), ‖c j‖ ≤ q) :
    c 0 ≠ 0 ∧ (∑ j ∈ Finset.univ.erase (0 : ZMod N), ‖c j / c 0‖) ≤ q := by
  let b := ∑ j ∈ Finset.univ.erase (0 : ZMod N), ‖c j‖
  have hb : 0 ≤ b := by unfold b; positivity
  change ‖c 0 - 1‖ + b ≤ q at h
  have h0 := norm_sub_norm_le (1 : ℂ) (c 0)
  rw [norm_one, norm_sub_rev] at h0
  have hp : 0 < ‖c 0‖ := by linarith
  refine ⟨norm_pos_iff.mp hp, ?_⟩
  simp only [norm_div, ← Finset.sum_div]
  apply (div_le_iff₀ hp).mpr
  change b ≤ q * ‖c 0‖
  have hn := norm_nonneg (c 0 - 1)
  have hq' : 0 ≤ q := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h0 hq']

theorem coeff_ne_zero (v : ZMod N → ℂ) :
    coeff v 0 ≠ 0 ↔ Fourier.transform N v 0 ≠ 0 := by
  simp only [coeff, neg_zero]
  have h : (Real.sqrt N : ℂ) ≠ 0 := Duality.root_ne N
  exact ⟨fun h' h0 => h' (by rw [h0, zero_div]), fun h' => div_ne_zero h' h⟩

theorem coeff_ratio (v : ZMod N → ℂ) (e : ZMod N) :
    coeff v e / coeff v 0 = electric v e := by
  simp only [coeff, neg_zero, electric]
  exact div_div_div_cancel_right₀ (Duality.root_ne N) _ _

theorem horizontal_coefficients (g : ZMod N → ℂ) {t s : ℝ}
    (ht : 0 ≤ t) (hs : ∑ j, ‖g j‖ ≤ s) (hq : Real.exp (t*s) - 1 < 1) :
    Fourier.transform N (Vpar t g) 0 ≠ 0 ∧
      (∑ e ∈ Finset.univ.erase (0 : ZMod N), ‖electric (Vpar t g) e‖) ≤
        Real.exp (t*s) - 1 := by
  have h := horizontal_error g t
  rw [Complex.norm_real, Real.norm_of_nonneg ht] at h
  have hc := normalize_mass (coeff (Vpar t g)) hq
    (h.trans (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs ht)) le_rfl))
  simpa only [coeff_ne_zero, coeff_ratio] using hc

theorem Wperp_coeff (p : ℕ) (g : ZMod N → ℂ) (t : ℂ) (x : ZMod N) :
    Wperp p t g x = coeff (Vpar t g) ((-1) ^ (p+1) * x) := by
  rw [Wperp, coeff_mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_right_comm _ j x, Vpar]
  ring

theorem sign_mass (a : ZMod N) (ha : a * a = 1) (w : ZMod N → ℂ) :
    (∑ j ∈ Finset.univ.erase (0 : ZMod N), ‖w (a*j)‖) =
    ∑ j ∈ Finset.univ.erase (0 : ZMod N), ‖w j‖ := by
  let e : Equiv.Perm (ZMod N) :=
    ⟨(a * ·), (a * ·), fun x => by simp [← mul_assoc, ha], fun x => by simp [← mul_assoc, ha]⟩
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    mul_zero]
  exact congrArg (· - ‖w 0‖) (Equiv.sum_comp e (fun x => ‖w x‖))

theorem magnetic_coefficients (p : ℕ) (g : ZMod N → ℂ) {t s : ℝ}
    (ht : 0 ≤ t) (hs : ∑ j, ‖g j‖ ≤ s) (hq : Real.exp (t*s) - 1 < 1) :
    Wperp p t g 0 ≠ 0 ∧
      (∑ e ∈ Finset.univ.erase (0 : ZMod N), ‖magnetic (Wperp p t g) e‖) ≤
        Real.exp (t*s) - 1 := by
  have ha : (-1 : ZMod N) ^ (p+1) * (-1) ^ (p+1) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  simp only [magnetic, Wperp_coeff, mul_zero, coeff_ne_zero, coeff_ratio, sign_mass _ ha]
  exact horizontal_coefficients g ht hs hq

end
end PolymerGas.Activity
