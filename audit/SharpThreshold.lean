import PolymerGas

#check PolymerGas.Percolation.expWeights
#print PolymerGas.Percolation.expWeights
#check PolymerGas.Percolation.expMean_deriv
#print PolymerGas.Percolation.expMean_deriv
#print axioms PolymerGas.Percolation.expMean_deriv

#check PolymerGas.Percolation.siteInfluence_relabel
#print PolymerGas.Percolation.siteInfluence_relabel
#print axioms PolymerGas.Percolation.siteInfluence_relabel

#check PolymerGas.Percolation.bitValue
#print PolymerGas.Percolation.bitValue
#check PolymerGas.Percolation.marginal
#print PolymerGas.Percolation.marginal
#check PolymerGas.Percolation.siteInfluence_nonneg
#print PolymerGas.Percolation.siteInfluence_nonneg
#print axioms PolymerGas.Percolation.siteInfluence_nonneg
#check PolymerGas.Percolation.site_covariance
#print PolymerGas.Percolation.site_covariance
#print axioms PolymerGas.Percolation.site_covariance
#check PolymerGas.Percolation.count_covariance
#print PolymerGas.Percolation.count_covariance
#print axioms PolymerGas.Percolation.count_covariance

#check PolymerGas.Percolation.choose_volume
#print PolymerGas.Percolation.choose_volume
#print axioms PolymerGas.Percolation.choose_volume
#check PolymerGas.Percolation.common_le_average
#print PolymerGas.Percolation.common_le_average
#print axioms PolymerGas.Percolation.common_le_average
#check PolymerGas.Percolation.large_influence
#print PolymerGas.Percolation.large_influence
#print axioms PolymerGas.Percolation.large_influence

#check PolymerGas.Gauge.response
#print PolymerGas.Gauge.response
#check PolymerGas.Gauge.marginal_site
#print PolymerGas.Gauge.marginal_site
#print axioms PolymerGas.Gauge.marginal_site
#check PolymerGas.Gauge.response_lower
#print PolymerGas.Gauge.response_lower
#print axioms PolymerGas.Gauge.response_lower
#check PolymerGas.Gauge.response_nonneg
#print PolymerGas.Gauge.response_nonneg
#print axioms PolymerGas.Gauge.response_nonneg
#check PolymerGas.Gauge.response_growth
#print PolymerGas.Gauge.response_growth
#print axioms PolymerGas.Gauge.response_growth

#check PolymerGas.Gauge.mean_odds
#print PolymerGas.Gauge.mean_odds
#print axioms PolymerGas.Gauge.mean_odds
#check PolymerGas.Gauge.count_bits
#print PolymerGas.Gauge.count_bits
#print axioms PolymerGas.Gauge.count_bits
#check PolymerGas.Gauge.mean_deriv
#print PolymerGas.Gauge.mean_deriv
#print axioms PolymerGas.Gauge.mean_deriv
#check PolymerGas.Gauge.mean_mono
#print PolymerGas.Gauge.mean_mono
#print axioms PolymerGas.Gauge.mean_mono
#check PolymerGas.Gauge.eventBit
#print PolymerGas.Gauge.eventBit
#check PolymerGas.Gauge.event_mean
#print PolymerGas.Gauge.event_mean
#print axioms PolymerGas.Gauge.event_mean
#check PolymerGas.Gauge.eventBit_mono
#print PolymerGas.Gauge.eventBit_mono
#print axioms PolymerGas.Gauge.eventBit_mono

#check PolymerGas.Gauge.imageEvent
#print PolymerGas.Gauge.imageEvent
#check PolymerGas.Gauge.imageEvent_mono
#print PolymerGas.Gauge.imageEvent_mono
#print axioms PolymerGas.Gauge.imageEvent_mono
#check PolymerGas.Gauge.imageEvent_bit
#print PolymerGas.Gauge.imageEvent_bit
#print axioms PolymerGas.Gauge.imageEvent_bit
#check PolymerGas.Gauge.common_influence
#print PolymerGas.Gauge.common_influence
#print axioms PolymerGas.Gauge.common_influence
#check PolymerGas.Gauge.imageCurve
#print PolymerGas.Gauge.imageCurve
#check PolymerGas.Gauge.imageCurve_range
#print PolymerGas.Gauge.imageCurve_range
#print axioms PolymerGas.Gauge.imageCurve_range
#check PolymerGas.Gauge.imageCurve_mono
#print PolymerGas.Gauge.imageCurve_mono
#print axioms PolymerGas.Gauge.imageCurve_mono
#check PolymerGas.Gauge.imageCurve_deriv
#print PolymerGas.Gauge.imageCurve_deriv
#print axioms PolymerGas.Gauge.imageCurve_deriv
#check PolymerGas.Gauge.middle_card_ge
#print PolymerGas.Gauge.middle_card_ge
#print axioms PolymerGas.Gauge.middle_card_ge
#check PolymerGas.Gauge.imageCurve_sharp
#print PolymerGas.Gauge.imageCurve_sharp
#print axioms PolymerGas.Gauge.imageCurve_sharp

#check PolymerGas.Gauge.imageCurve_escape
#print PolymerGas.Gauge.imageCurve_escape
#print axioms PolymerGas.Gauge.imageCurve_escape
#check PolymerGas.Gauge.imageCurve_above
#print PolymerGas.Gauge.imageCurve_above
#print axioms PolymerGas.Gauge.imageCurve_above
#check PolymerGas.Gauge.imageCurve_below
#print PolymerGas.Gauge.imageCurve_below
#print axioms PolymerGas.Gauge.imageCurve_below
#check PolymerGas.Gauge.middle_of_critical_full
#print PolymerGas.Gauge.middle_of_critical_full
#print axioms PolymerGas.Gauge.middle_of_critical_full

namespace PolymerGas.Review
open Gauge Percolation
open scoped Classical
noncomputable section

example (u : ℝ) :
    HasDerivAt (fun v => mean (expWeights (fun _ : Unit => 2) (fun _ => 3) v)
      (fun _ => 7)) 0 u := by
  have h := expMean_deriv (fun _ : Unit => 2) (fun _ => 3) (fun _ => 7)
    (fun _ => by norm_num) u
  have he (g : Unit → ℝ) (hg : 0 < g ()) (f : Unit → ℝ) : mean g f = f () := by
    simp [mean, mul_div_cancel_left₀ _ hg.ne']
  rw [he _ (by unfold expWeights; positivity), he _ (by unfold expWeights; positivity),
    he _ (by unfold expWeights; positivity), sub_self] at h
  exact h

example (u : ℝ) (i j : (middle 3 0 0).cell (0+1+1)) :
    siteInfluence (oddsLaw u (middle 3 0 0) 0) (eventBit (imageEvent 3 0 false 0)) i =
    siteInfluence (oddsLaw u (middle 3 0 0) 0) (eventBit (imageEvent 3 0 false 0)) j :=
  common_influence 3 0 false 0 u i j

example {I : Type} [Fintype I] [DecidableEq I] (w f : (I → Bool) → ℝ) (i : I) :
    siteInfluence w f i = siteInfluence w f i :=
  siteInfluence_relabel w f (Equiv.refl _) i i (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

example : (3:ℝ)/64 - 1/22 = 1/704 ∧ (8:ℝ)*704^2 = 3964928 := by norm_num

end
end PolymerGas.Review
