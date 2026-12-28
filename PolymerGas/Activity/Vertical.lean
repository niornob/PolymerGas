import PolymerGas.Activity.Column
import PolymerGas.Duality.Weights
import PolymerGas.Gas.Local

/-! The two vertical factors coincide after normalization. A single initial
label is shared by the whole column, including zero-duration intervals. -/

namespace PolymerGas.Activity
open Gas Quantum
noncomputable section

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I]

theorem vertical_zero (t J : ℂ) :
    Wpar t J (0 : ZMod N) ≠ 0 ∧ Fourier.transform N (Vperp t J) 0 ≠ 0 := by
  have h := Duality.Vperp_dual t J (0 : ZMod N)
  rw [neg_zero] at h
  rw [h]
  exact ⟨Complex.exp_ne_zero _, mul_ne_zero (inv_ne_zero (Duality.root_ne N)) (Complex.exp_ne_zero _)⟩

theorem vertical_eq (t J : ℂ) (x : ZMod N) :
    electric (Vperp t J) x = magnetic (Wpar t J) x := by
  have h := Duality.Vperp_dual t J (0 : ZMod N)
  rw [neg_zero] at h
  rw [electric, magnetic, Duality.Vperp_dual, h, mul_div_mul_left _ _ (inv_ne_zero (Duality.root_ne N))]

omit [NeZero N] in
theorem vertical_norm (t J : ℝ) (x : ZMod N) :
    ‖magnetic (Wpar t J) x‖ = Real.exp (-J * (if x = 0 then 0 else t)) := by
  rw [magnetic, Wpar, Wpar, ← Complex.exp_sub, Complex.norm_exp]
  by_cases hx : x = 0
  · simp [hx]
  · simp [delta, hx, mul_comm t J]

omit [NeZero N] in
theorem column_product (t : I → ℝ) (u : I → ZMod N) (J : ℝ) :
    (∏ i, ‖magnetic (Wpar (t i) J) (u i)‖) =
      Real.exp (-J * ∑ i, if u i = 0 then 0 else t i) := by
  simp only [vertical_norm, ← Real.exp_sum, Finset.mul_sum]

omit [NeZero N] in
theorem persistent_cost (t : I → ℝ) (u : I → ZMod N) (J Jmin τ : ℝ)
    (hj : 0 ≤ Jmin) (hJ : Jmin ≤ J) (ht : 0 ≤ τ) (hd : τ/2 ≤ ∑ i, t i)
    (hu : ∀ i, u i ≠ 0) :
    (∏ i, ‖magnetic (Wpar (t i) J) (u i)‖) ≤ Real.exp (-Jmin * τ/2) := by
  simp only [column_product, if_neg (hu _)]
  rw [Real.exp_le_exp, neg_mul, neg_mul, neg_div, neg_le_neg_iff, mul_div_assoc]
  exact mul_le_mul hJ hd (by positivity) (hj.trans hJ)

theorem free_column (t : I → ℝ) (u : I → ZMod N) (β J Jmin : ℝ) (hb : 0 < β)
    (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = β) (hJ : Jmin ≤ J) :
    (∑ x : ZMod N, ∏ i, ‖electric (Vperp (t i) J) (x + u i)‖) ≤
      1 + ((N : ℝ) - 1) * Real.exp (-β * Jmin) := by
  simp only [vertical_eq, vertical_norm, ← Real.exp_sum, ← Finset.mul_sum]
  refine (column_convexity t u β J hb ht hs).trans ?_
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hJ (by linarith))) (by linarith))

end
end PolymerGas.Activity
