import PolymerGas.Activity.LargeMass

/-! Uniform in the number of blocks as long as m ≤ 8L. -/

namespace PolymerGas.Thermal
open Activity Filter Topology
noncomputable section

variable {D m L r : ℕ} {b : ℝ}

def decayRate (D : ℕ) (b : ℝ) := -Real.log (ratio D b) / (2 * D)
def decayFactor (D : ℕ) (b : ℝ) := 18 * (2:ℝ)^D * 8 / ratio D b

theorem short_volume (hm : m ≤ 8 * L) :
    volume D L m ≤ 2^D * 8 * (L:ℝ)^(D+1) := by
  have he : (m:ℝ) ≤ 8 * (L:ℝ) := by exact_mod_cast hm
  unfold volume
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^D * L^D by positivity)).trans_eq (by ring)

theorem short_cutoff (D : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ m ≤ 8 * L, 2 * largeCost D m L ≤ Real.log (3/2) := by
  have ht := (largeCost_zero (D+1) 1).const_mul 8
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1:ℝ) < 3/2)))]
    with L hL
  intro m hm
  apply le_trans _ hL.le
  rw [largeCost,largeCost]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (short_volume (D := D) hm) (Real.exp_pos _).le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold volume
  push_cast
  rw [pow_succ (2:ℝ)]
  ring

theorem decay_positive (hd : 0 < D) (hb : 0 < b) (ht : b ≤ threshold D) :
    0 < decayFactor D b ∧ 0 < decayRate D b := by
  obtain ⟨hp,hl,_⟩ := ratio_bound D hb ht
  unfold decayRate decayFactor
  exact ⟨by positivity,div_pos (neg_pos.mpr (Real.log_neg hp hl)) (by positivity)⟩

theorem index_lt (hr : 0 < r) {k : ℕ} (hk : k ≤ D) :
    2 * k * ((r-1)/(2*D)) < r :=
  ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk)).trans
    (Nat.mul_div_le (r-1) (2*D))).trans_lt (by omega)

theorem short_decay (hd : 0 < D) (hb : 0 < b) (ht : b ≤ threshold D)
    (hm : m ≤ 8 * L) (r : ℕ) :
    18 * volume D L m * ratio D b ^ ((r-1)/(2*D)) ≤
      decayFactor D b * (L:ℝ)^(D+1) * Real.exp (-decayRate D b * r) := by
  obtain ⟨hp,hl,_⟩ := ratio_bound D hb ht
  let j := (r-1)/(2*D)
  have hq : r ≤ (j+1) * (2*D) := by
    have hu := (Nat.div_lt_iff_lt_mul (show 0 < 2*D by omega)).mp (Nat.lt_succ_self j)
    change r - 1 < (j+1) * (2*D) at hu
    omega
  have hq' : (r:ℝ) ≤ ((j:ℝ)+1) * (2*D) := by exact_mod_cast hq
  have he : ratio D b ^ j * ratio D b ≤ Real.exp (-decayRate D b * r) := by
    rw [← pow_succ,← Real.exp_log hp,← Real.exp_nat_mul,Real.exp_le_exp]
    unfold decayRate
    push_cast
    rw [neg_div, neg_neg, div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonpos_left hq' (Real.log_neg hp hl).le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (short_volume (D := D) hm)
    (by norm_num : (0:ℝ) ≤ 18)) ((le_div_iff₀ hp).mpr he) (by positivity) (by positivity)).trans_eq ?_
  unfold decayFactor
  ring

end
end PolymerGas.Thermal
