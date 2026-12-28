import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PolymerGas.Percolation
open Filter Topology

noncomputable def cutoff (r : ℕ) (x : ℝ) : ℕ := ⌊(2:ℝ)^r * x⌋₊

noncomputable def rounded (r : ℕ) (x : ℝ) : ℝ := (cutoff r x : ℝ) / (2:ℝ)^r

theorem cutoff_mono (r : ℕ) : Monotone (cutoff r) := by
  intro x y hxy
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity))

theorem cutoff_le (r : ℕ) {x : ℝ} (hx : x ≤ 1) : cutoff r x ≤ 2^r := by
  have h := cutoff_mono r hx
  have hp : cutoff r 1 = 2^r := by
    unfold cutoff
    rw [mul_one]
    rw [show (2:ℝ)^r = (2^r:ℕ) by norm_cast]
    exact Nat.floor_natCast _
  exact h.trans_eq hp

theorem rounded_error (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |rounded r x - x| ≤ (1/2:ℝ)^r := by
  have hp : 0 < (2:ℝ)^r := by positivity
  have hf := Nat.floor_le (show 0 ≤ (2:ℝ)^r * x by positivity)
  have hu := Nat.lt_floor_add_one ((2:ℝ)^r * x)
  unfold rounded cutoff
  rw [abs_le]
  have hs : (1/2:ℝ)^r = ((2:ℝ)^r)⁻¹ := by
    rw [one_div, inv_pow]
  have hi : ((2:ℝ)^r)⁻¹ * (2:ℝ)^r = 1 := inv_mul_cancel₀ hp.ne'
  constructor
  · rw [hs, le_sub_iff_add_le]
    rw [le_div_iff₀ hp]
    nlinarith [hu, hi]
  · rw [hs, sub_le_iff_le_add]
    rw [div_le_iff₀ hp]
    nlinarith [hf, hi]

theorem rounded_tendsto (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun r : ℕ => rounded r x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun r : ℕ => (1/2:ℝ)^r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbound : ∀ r, ‖rounded r x - x‖ ≤ (1/2:ℝ)^r := by
    intro r
    simpa [Real.norm_eq_abs] using rounded_error r hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hbound)

end PolymerGas.Percolation
