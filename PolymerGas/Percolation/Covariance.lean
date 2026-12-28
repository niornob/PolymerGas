import PolymerGas.Percolation.Tilt

/-! Split the covariance of the number of open sites into conditional
influences, keeping the full dependence between sites. -/
namespace PolymerGas.Percolation
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
  {w : (I → Bool) → ℝ} (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
  (f : (I → Bool) → ℝ)

def bitValue (j : I) (x : I → Bool) : ℝ := if x j then 1 else 0

def marginal (w : (I → Bool) → ℝ) (j : I) := ∑ x, atSite w j true x

include hw in
theorem siteInfluence_nonneg (hl : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y))
    (hf : 0 ≤ f) (hm : Monotone f) (j : I) : 0 ≤ siteInfluence w f j :=
  sub_nonneg.mpr (pinned_mean_mono hw hl {j} f hf hm
    (show (fun _ => false : I → Bool) ≤ (fun _ => true) from fun _ => (by decide : false ≤ true)))

include hw hs

theorem site_covariance (j : I) :
    (∑ x, w x * (bitValue j x * f x)) - (∑ x, w x * bitValue j x) * mean w f =
      marginal w j * (1 - marginal w j) * siteInfluence w f j := by
  have hsum (e : Bool) :
      (∑ x, atSite w j e x) * mean (atSite w j e) f = ∑ x, atSite w j e x * f x := by
    exact mul_div_cancel₀ _ (pinned_total_pos hw {j} (fun _ => e)).ne'
  have hpair (x) : atSite w j false x + atSite w j true x = w x := by
    cases h : x j <;> simp [atSite, pinned, h]
  have hfalse : ∑ x, atSite w j false x = 1 - marginal w j := by
    rw [eq_sub_iff_add_eq, marginal, ← Finset.sum_add_distrib]
    simp only [hpair, hs]
  have hmean : mean w f = (1 - marginal w j) * mean (atSite w j false) f +
      marginal w j * mean (atSite w j true) f := by
    rw [← hfalse, marginal, hsum, hsum, ← Finset.sum_add_distrib, mean, hs, div_one]
    simp only [← add_mul, hpair]
  have he (x) : w x * bitValue j x = atSite w j true x := by
    cases h : x j <;> simp [atSite, pinned, h, bitValue]
  simp only [← mul_assoc, he]
  rw [← hsum, hmean, siteInfluence, marginal]
  ring

theorem count_covariance :
    mean w (fun x => (∑ j, bitValue j x) * f x) -
      mean w (fun x => ∑ j, bitValue j x) * mean w f =
    ∑ j, marginal w j * (1 - marginal w j) * siteInfluence w f j := by
  simp_rw [← site_covariance hw hs f]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_comm,
    Finset.sum_comm (f := fun j x => w x * bitValue j x)]
  simp only [mean, hs, div_one, Finset.sum_mul, Finset.mul_sum]

end
end PolymerGas.Percolation
