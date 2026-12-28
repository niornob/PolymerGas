import PolymerGas.Cluster.Expansion

/-! Telescoping complex multipliers, including the zero multiplier. -/

namespace PolymerGas.Cluster
noncomputable section

theorem multiplier_change {I : Type} (s : Finset I) (w : I → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖1 - ∏ i ∈ s, w i‖ ≤ ∑ i ∈ s, ‖1 - w i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have eq : 1 - w i * ∏ j ∈ s, w j = (1 - w i) + w i * (1 - ∏ j ∈ s, w j) := by ring
    rw [eq]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans ih

variable {P : Type} [Fintype P] (ζ : P → P → ℂ) (z : P → ℂ) (a : P → ℝ) (w : P → ℂ)

def change (z w : P → ℂ) (x : P) := w x * z x

def delta (n : ℕ) := ((n+1).factorial : ℝ)⁻¹ *
  ∑ u : Fin (n+1) → P, ‖connectedWeight ζ (change z w) u - connectedWeight ζ z u‖

theorem kp_nonneg (hk : KP ζ z a) (x : P) : 0 ≤ a x :=
  le_trans (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le) (hk x)

theorem kp_change (hk : KP ζ z a) (hw : ∀ x, ‖w x‖ ≤ 1) :
    KP ζ (change z w) a := by
  intro x
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hk x)
  rw [change, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (hw y)) (norm_nonneg _)) (Real.exp_pos _).le

omit [Fintype P] in
theorem weight_change (hw : ∀ x, ‖w x‖ ≤ 1) {n : ℕ} (u : Fin n → P) :
    ‖connectedWeight ζ (change z w) u - connectedWeight ζ z u‖ ≤
      ∑ i, ‖1 - w (u i)‖ * ‖connectedWeight ζ z u‖ := by
  have he : connectedWeight ζ (change z w) u =
      (∏ i, w (u i)) * connectedWeight ζ z u := by
    simp only [connectedWeight, change, Finset.prod_mul_distrib, mul_assoc]
  rw [he, norm_sub_rev, ← one_sub_mul, norm_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (multiplier_change _ _ fun _ => hw _) (norm_nonneg _)

theorem delta_nonneg (n : ℕ) : 0 ≤ delta ζ z w n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem delta_coeff (n : ℕ) :
    ‖logCoeff ζ (change z w) (n+1) - logCoeff ζ z (n+1)‖ ≤ delta ζ z w n := by
  rw [logCoeff, logCoeff, ← mul_sub, connectedSum, connectedSum, ← Finset.sum_sub_distrib,
    norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

end
end PolymerGas.Cluster
