import PolymerGas.Percolation.Transfer
import PolymerGas.Percolation.Covariance

/-! Choosing the degree before the volume gives a uniform lower bound
for the sum of the conditional influences of a symmetric event. -/
namespace PolymerGas.Percolation
open scoped Classical
noncomputable section

theorem choose_volume {ε C : ℝ} (he : 0 < ε) (hc : 0 < C) :
    ∃ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ m : ℝ, B < m →
      2 * C / ((k:ℝ)+1) + 3^k * (2*C) * Real.sqrt (C/m) < 4 * ε * ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*C / (2*ε^2))
  have h : 2*C / ((k:ℝ)+1) < 2*ε^2 := by
    rw [div_lt_iff₀ (by positivity), mul_comm (2*ε^2)]
    exact (div_lt_iff₀ (by positivity : 0 < 2*ε^2)).mp (by linarith)
  let A := (3:ℝ)^k * (2*C)
  have ha : 0 < A := by unfold A; positivity
  let δ := 2*ε^2 / A
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨k,C/δ^2,by positivity,?_⟩
  intro m hm
  have hm' : 0 < m := lt_trans (by positivity) hm
  have hr : Real.sqrt (C/m) < δ := by
    rw [Real.sqrt_lt' hp, div_lt_iff₀ hm', mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < δ^2)).mp hm
  have hs : A * Real.sqrt (C/m) < 2*ε^2 := by
    rw [mul_comm, ← lt_div_iff₀ ha]
    exact hr
  change _ + A * _ < _
  linarith

variable {I : Type} [Fintype I] [DecidableEq I] {w f : (I → Bool) → ℝ}

omit [DecidableEq I] in
theorem common_le_average (J : I → ℝ) (hs : ∀ i j, J i = J j) (i : I) :
    J i = (∑ j, J j) / (Fintype.card I : ℝ) := by
  letI : Nonempty I := ⟨i⟩
  have he : (∑ j, J j) = (Fintype.card I : ℝ) * J i := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun j _ => hs j i)
  rw [he, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem large_influence {ε C B : ℝ} {k : ℕ} (he : 0 < ε) (hb : 0 < B)
    (hB : ∀ m : ℝ, B < m →
      2 * C / ((k:ℝ)+1) + 3^k * (2*C) * Real.sqrt (C/m) < 4 * ε * ε)
    (hm : B < Fintype.card I) (hw : ∀ x, 0 < w x)
    (hl : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y))
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hf' : Monotone f)
    (hs : ∀ i j, siteInfluence w f i = siteInfluence w f j)
    (hlo : ε ≤ mean w f) (hhi : mean w f ≤ 1-ε) :
    C < ∑ i, siteInfluence w f i := by
  by_contra! ht
  have hu (i) : siteInfluence w f i ≤ C / Fintype.card I := by
    rw [common_le_average _ hs i]
    exact div_le_div_of_nonneg_right ht (hb.trans hm).le
  have hh : 4 * ε * ε ≤ 4 * mean w f * (1 - mean w f) :=
    mul_le_mul (by linarith) (by linarith) he.le (by linarith)
  have hd := dependent_influence_bound hw hl hf hf' k _ hu
  apply (not_le.mpr (hB _ hm))
  apply (hh.trans hd).trans
  have hh' := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)
  exact add_le_add (div_le_div_of_nonneg_right hh' (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' (by positivity))
      (Real.sqrt_nonneg _))

end
end PolymerGas.Percolation
