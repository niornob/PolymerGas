import PolymerGas.Percolation.Response
import PolymerGas.Percolation.ExpMean
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Differentiating with respect to log odds gives the variance-weighted
sum of the conditional influences, for the actual normalized law. -/
namespace PolymerGas.Gauge
open Percolation
open scoped Classical
noncomputable section
variable {N : ℕ} [Fact N.Prime] (X : Cellular (ZMod N)) (p : ℕ)
  (f : OpenSet X p → ℝ)

theorem mean_odds (u : ℝ) : mean (oddsLaw u X p) f = mean (oddsWeight u X p) f := by
  rw [mean, oddsLaw_total, div_one, mean]
  simp only [oddsLaw, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, Finset.sum_mul]

omit [Fact N.Prime] in
theorem count_bits (x : OpenSet X p) : (openCount X p x : ℝ) = ∑ j, bitValue j x := by
  simp [openCount, bitValue]

theorem mean_deriv (u : ℝ) :
    HasDerivAt (fun t => mean (oddsLaw t X p) f) (response X p f u) u := by
  let c (x : OpenSet X p) := (N:ℝ) ^ betti X p x
  let t (x : OpenSet X p) := (openCount X p x : ℝ)
  have h := expMean_deriv c t f
    (fun x => pow_pos (Nat.cast_pos.mpr (Fact.out : N.Prime).pos) _) u
  have hw (v) : expWeights c t v = oddsWeight v X p := rfl
  simp only [hw, ← mean_odds] at h
  have he := count_covariance (oddsLaw_pos u X p) (oddsLaw_total u X p) f
  simp only [← count_bits, marginal_site] at he
  rw [response, ← he]
  exact h

theorem mean_mono (hf : 0 ≤ f) (hm : Monotone f) :
    Monotone (fun t => mean (oddsLaw t X p) f) :=
  monotone_of_hasDerivAt_nonneg (mean_deriv X p f) (response_nonneg X p f hf hm)

def eventBit {I : Type} (A : I → Prop) (x : I) : ℝ := if A x then 1 else 0

theorem event_mean (A : OpenSet X p → Prop) (u : ℝ) :
    event (oddsLaw u X p) A = mean (oddsLaw u X p) (eventBit A) := by
  rw [mean, oddsLaw_total, div_one, event]
  simp [eventBit]

theorem eventBit_mono {I : Type} [Preorder I] {A : I → Prop}
    (h : ∀ {x y}, x ≤ y → A x → A y) : Monotone (eventBit A) := by
  intro x y hxy
  by_cases hx : A x
  · simp [eventBit, hx, h hxy hx]
  · simp [eventBit, hx]
    split <;> norm_num

end
end PolymerGas.Gauge
