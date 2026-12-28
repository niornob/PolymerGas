import PolymerGas.Thermal.LightClusters

/-! A common estimate for the short circle and its double. The integer
cutoff loses at most one unit in the exponential. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Filter Topology

def coverCost (D L : ℕ) := 8 * largeCost (D+1) 1 L

def coverError (D L : ℕ) := (2 * Real.exp 1 + 8) * coverCost D L

theorem cover_small (D : ℕ) :
    ∀ᶠ L : ℕ in atTop, coverCost D L ≤ 1/8 ∧ coverError D L ≤ 1/6 := by
  have hc : Tendsto (coverCost D) atTop (𝓝 0) := by
    simpa [coverCost] using (largeCost_zero (D+1) 1).const_mul 8
  have he : Tendsto (coverError D) atTop (𝓝 0) := by
    simpa [coverError] using hc.const_mul (2 * Real.exp 1 + 8)
  exact (hc.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))).and
    (he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/6)))

variable {D L m : ℕ} (hm : m ≤ 16 * L) (hc : coverCost D L ≤ 1/8)

include hm in
theorem cost_le : largeCost D m L ≤ coverCost D L := by
  have he : (m:ℝ) ≤ 16 * L := by exact_mod_cast hm
  unfold coverCost largeCost volume
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity :
    (0:ℝ) ≤ 2^D * L^D)) (Real.exp_pos _).le).trans_eq ?_
  push_cast
  rw [pow_succ,pow_succ]
  ring

include hm hc in
theorem correction_le :
    errorBound D m L ≤ 4 * coverCost D L ∧ errorBound D m L ≤ 1/2 := by
  have hl := cost_le (D := D) hm
  have hz : 0 ≤ largeCost D m L := by unfold largeCost volume; positivity
  have h : |2 * largeCost D m L| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_le h)
  rw [abs_of_nonneg (show 0 ≤ 2 * largeCost D m L by positivity)] at he
  unfold errorBound
  constructor <;> linarith

include hm hc in
theorem cover_budget :
    2^(D+1)*(L:ℝ)^D*m*Real.exp (-((L/8:ℕ):ℝ)) + 2 * errorBound D m L ≤
      coverError D L := by
  have hf : (L:ℝ) ≤ ((L/8:ℕ):ℝ)*8+8 := by exact_mod_cast (show L ≤ L/8*8+8 by omega)
  have hx : Real.exp (-((L/8:ℕ):ℝ)) ≤ Real.exp 1 * Real.exp (-(L:ℝ)/8) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  unfold coverError
  rw [add_mul]
  refine add_le_add ?_ (by linarith [(correction_le hm hc).1])
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost_le hm) (by positivity :
    0 ≤ 2 * Real.exp 1))
  unfold largeCost volume
  rw [pow_succ]
  exact le_of_eq (by ring)

end
end PolymerGas.Thermal
