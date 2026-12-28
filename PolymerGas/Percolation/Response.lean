import PolymerGas.Percolation.Growth
import PolymerGas.Percolation.Variance

/-! A lower bound uniform in the cellular data, event and log odds on
a fixed interval, once all the conditional influences agree. -/
namespace PolymerGas.Gauge
open Percolation
open scoped Classical
noncomputable section

variable {N : ℕ} [Fact N.Prime] (X : Cellular (ZMod N)) (p : ℕ)
  (f : OpenSet X p → ℝ)

def response (u : ℝ) := ∑ j, siteProb X p j u * (1 - siteProb X p j u) *
  siteInfluence (oddsLaw u X p) f j

theorem marginal_site (j : X.cell (p+1+1)) (u : ℝ) :
    marginal (oddsLaw u X p) j = siteProb X p j u := by
  unfold marginal siteProb event
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x j = true <;> simp [atSite, pinned, hx]

theorem response_lower (hf : 0 ≤ f) (hm : Monotone f) {a u b : ℝ} (ha : a ≤ u) (hb : u ≤ b) :
    sigmoid (a - Real.log N) * (1 - sigmoid b) *
        (∑ j, siteInfluence (oddsLaw u X p) f j) ≤ response X p f u := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (site_variance X p j ha hb).2
    (siteInfluence_nonneg (oddsLaw_pos u X p) f (fun x y => oddsLaw_lattice X p x y u) hf hm j)

theorem response_nonneg (hf : 0 ≤ f) (hm : Monotone f) (u : ℝ) :
    0 ≤ response X p f u := by
  apply le_trans _ (response_lower X p f hf hm (le_refl u) (le_refl u))
  exact mul_nonneg (mul_nonneg (sigmoid_pos _).le (sub_nonneg.mpr (sigmoid_lt_one _).le))
    (Finset.sum_nonneg fun j _ =>
      siteInfluence_nonneg (oddsLaw_pos u X p) f (fun x y => oddsLaw_lattice X p x y u) hf hm j)

theorem response_growth (N : ℕ) [Fact N.Prime] (a b : ℝ) {ε R : ℝ}
    (he : 0 < ε) (hr : 0 < R) :
    ∃ B : ℝ, ∀ (X : Cellular (ZMod N)) (p : ℕ) (f : OpenSet X p → ℝ) (u : ℝ),
      B < Fintype.card (X.cell (p+1+1)) → a ≤ u → u ≤ b →
      (∀ x, f x = 0 ∨ f x = 1) → Monotone f →
      (∀ i j, siteInfluence (oddsLaw u X p) f i = siteInfluence (oddsLaw u X p) f j) →
      ε ≤ mean (oddsLaw u X p) f → mean (oddsLaw u X p) f ≤ 1-ε →
      R < response X p f u := by
  let v := sigmoid (a - Real.log N) * (1 - sigmoid b)
  have hv : 0 < v := mul_pos (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _))
  obtain ⟨k,B,hb,hB⟩ := choose_volume he (div_pos hr hv)
  refine ⟨B, ?_⟩
  intro X p f u hm ha hu hf hf' hs hlo hhi
  have hn : 0 ≤ f := by
    intro x
    rcases hf x with h | h <;> simp [h]
  apply lt_of_lt_of_le _ (response_lower X p f hn hf' ha hu)
  rw [mul_comm, ← div_lt_iff₀ hv]
  exact large_influence he hb hB hm (oddsLaw_pos u X p)
    (fun x y => oddsLaw_lattice X p x y u) hf hf' hs hlo hhi

end
end PolymerGas.Gauge
