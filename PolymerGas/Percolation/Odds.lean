import PolymerGas.Gauge.Middle

/-! The normalized exponential family at strictly interior opening probabilities. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

def logOdds (x : ℝ) := Real.log (x / (1 - x))

theorem logOdds_lt {x r : ℝ} (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) :
    logOdds x < Real.log r ↔ x < r / (1+r) := by
  rw [logOdds, Real.log_lt_log_iff (div_pos hx (sub_pos.mpr hx')) hr,
    div_lt_iff₀ (sub_pos.mpr hx'), lt_div_iff₀ (by linarith : 0 < 1+r)]
  constructor <;> intro h <;> nlinarith

theorem lt_logOdds {x r : ℝ} (hx : 0 < x) (hx' : x < 1) (hr : 0 < r) :
    Real.log r < logOdds x ↔ r / (1+r) < x := by
  rw [logOdds, Real.log_lt_log_iff hr (div_pos hx (sub_pos.mpr hx')),
    lt_div_iff₀ (sub_pos.mpr hx'), div_lt_iff₀ (by linarith : 0 < 1+r)]
  constructor <;> intro h <;> nlinarith

theorem open_strict {t : ℝ} (ht : 0 < t) : 0 < openProb t :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

variable {N : ℕ} [Fact N.Prime] (u : ℝ) (X : Cellular (ZMod N)) (p : ℕ)

def openCount (y : OpenSet X p) : ℕ :=
  ∑ c, if y c then 1 else 0

omit [Fact N.Prime] in
theorem openCount_eq_card (y : OpenSet X p) :
    openCount X p y = Fintype.card (OpenCells X p y) := by
  rw [openCount, ← Finset.sum_filter, Finset.sum_subtype _ (p := fun c => y c = true) (by simp)]
  · simp [OpenCells]
  · infer_instance

def oddsWeight (y : OpenSet X p) :=
  Real.exp (u * openCount X p y) * (N : ℝ) ^ betti X p y

def oddsLaw (y : OpenSet X p) :=
  oddsWeight u X p y / ∑ z, oddsWeight u X p z

theorem oddsWeight_pos (y : OpenSet X p) : 0 < oddsWeight u X p y :=
  mul_pos (Real.exp_pos _) (pow_pos (Nat.cast_pos.mpr (Fact.out : N.Prime).pos) _)

theorem oddsLaw_pos (y : OpenSet X p) : 0 < oddsLaw u X p y :=
  div_pos (oddsWeight_pos _ _ _ _)
    (Finset.sum_pos (fun _ _ => oddsWeight_pos _ _ _ _) Finset.univ_nonempty)

theorem oddsLaw_total : ∑ y, oddsLaw u X p y = 1 := by
  unfold oddsLaw
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => oddsWeight_pos _ _ _ _) Finset.univ_nonempty).ne'

theorem clusterWeight_odds {t : ℝ} (ht : 0 < t) (y : OpenSet X p) :
    clusterWeight t X p y = (1 - openProb t) ^ Fintype.card (X.cell (p+1+1)) *
      oddsWeight (logOdds (openProb t)) X p y := by
  have hc := sub_pos.mpr (open_range t ht.le).2
  have he := Real.exp_log (div_pos (open_strict ht) hc)
  unfold clusterWeight oddsWeight
  rw [← mul_assoc]
  congr 1
  unfold bernoulli openCount logOdds
  simp only [Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  cases h : y c <;> simp [he, mul_div_cancel₀ _ hc.ne']

theorem oddsLaw_eq_prcm {t : ℝ} (ht : 0 < t) :
    oddsLaw (logOdds (openProb t)) X p = prcm t X p := by
  funext y
  unfold prcm clusterSum
  simp only [clusterWeight_odds X p ht, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (pow_pos (sub_pos.mpr (open_range t ht.le).2) _).ne']
  rfl

end
end PolymerGas.Gauge
