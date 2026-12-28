import PolymerGas.Percolation.SingleSite
import PolymerGas.Percolation.Conditional

/-! One-site probabilities and a volume-independent variance lower bound. -/
namespace PolymerGas.Gauge
open scoped Classical
open Percolation Function
noncomputable section

def sigmoid (u : ℝ) := Real.exp u / (1 + Real.exp u)

theorem sigmoid_pos (u : ℝ) : 0 < sigmoid u :=
  div_pos (Real.exp_pos _) (by positivity)

theorem sigmoid_lt_one (u : ℝ) : sigmoid u < 1 := by
  rw [sigmoid, div_lt_iff₀ (by positivity : 0 < 1 + Real.exp u)]
  linarith

theorem sigmoid_mono : Monotone sigmoid := by
  intro a b h
  unfold sigmoid
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.exp_le_exp.mpr h]

variable {N : ℕ} [Fact N.Prime] (X : Cellular (ZMod N)) (p : ℕ)
  (j : X.cell (p+1+1))

theorem opening_mono (u : ℝ) :
    Monotone (givenRest (oddsLaw u X p) j) :=
  givenRest_mono (oddsLaw_pos u X p) (fun x y => oddsLaw_lattice X p x y u) j

theorem opening_cases (u : ℝ) (x : OpenSet X p) :
    givenRest (oddsLaw u X p) j x = sigmoid u ∨
    givenRest (oddsLaw u X p) j x = sigmoid (u - Real.log N) := by
  have he (v : ℝ) (h : oddsWeight u X p (update x j true) =
      Real.exp v * oddsWeight u X p (update x j false)) :
      givenRest (oddsLaw u X p) j x = sigmoid v := by
    have hh : oddsLaw u X p (update x j true) =
        Real.exp v * oddsLaw u X p (update x j false) := by
      rw [oddsLaw, oddsLaw, h, mul_div_assoc]
    have hp := oddsLaw_pos u X p (update x j false)
    rw [givenRest, hh, sigmoid, ← one_add_mul, mul_div_mul_right _ _ hp.ne']
  exact Or.imp (he u) (he _) (oddsWeight_update X p x j u)

theorem opening_bounds {a u b : ℝ} (ha : a ≤ u) (hb : u ≤ b) (x : OpenSet X p) :
    sigmoid (a - Real.log N) ≤ givenRest (oddsLaw u X p) j x ∧
    givenRest (oddsLaw u X p) j x ≤ sigmoid b := by
  have hn := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (Fact.out : N.Prime).one_le)
  rcases opening_cases X p j u x with h | h <;>
    rw [h] <;> constructor <;> apply sigmoid_mono <;> linarith

def siteProb (u : ℝ) := event (oddsLaw u X p) (fun x => x j = true)

theorem site_bounds {a u b : ℝ} (ha : a ≤ u) (hb : u ≤ b) :
    sigmoid (a - Real.log N) ≤ siteProb X p j u ∧ siteProb X p j u ≤ sigmoid b := by
  have he : siteProb X p j u = ∑ x, if x j then oddsLaw u X p x else 0 := by
    unfold siteProb event
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x j = true <;> simp [h]
  rw [he]
  simpa only [oddsLaw_total, div_one] using
    marginal_bounds (oddsLaw_pos u X p) j (opening_bounds X p j ha hb)

theorem site_variance {a u b : ℝ} (ha : a ≤ u) (hb : u ≤ b) :
    let v := sigmoid (a - Real.log N) * (1 - sigmoid b)
    0 < v ∧ v ≤ siteProb X p j u * (1 - siteProb X p j u) := by
  obtain ⟨hl,hu⟩ := site_bounds X p j ha hb
  have hv := sub_pos.mpr (sigmoid_lt_one b)
  exact ⟨mul_pos (sigmoid_pos _) hv, mul_le_mul hl (sub_le_sub_left hu 1) hv.le
    ((sigmoid_pos _).le.trans hl)⟩

end
end PolymerGas.Gauge
