import PolymerGas.Activity.Lengths
import PolymerGas.Cubical.Balanced
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp

/-! A consecutive balanced partition, with the longer blocks first. -/

namespace PolymerGas.Activity
open Cubical.TimeBlocks
noncomputable section

def cut (M m i : ℕ) := i * (M / m) + min i (M % m)

def width (M m i : ℕ) := cut M m (i+1) - cut M m i

theorem width_eq {M m : ℕ} [NeZero m] (hM : m ≤ M) (i : ℕ) :
    width M m i = M / m ∨ (0 < M % m ∧ width M m i = M / m + 1) := by
  have he : width M m i = M/m + if i < M%m then 1 else 0 := balanced_length hM i
  split at he
  · exact .inr ⟨by omega,he⟩
  · exact .inl he

theorem blocks_pos {β τ : ℝ} (ht : 0 < τ) (hb : τ ≤ β) : 0 < ⌊β / τ⌋₊ := by
  exact Nat.floor_pos.mpr ((one_le_div ht).mpr hb)

theorem block_duration {M : ℕ} {β τ : ℝ} (ht : 0 < τ) (hb : τ ≤ β)
    (hM : ⌊β / τ⌋₊ ≤ M) (i : ℕ) :
    τ/2 ≤ width M ⌊β / τ⌋₊ i * (β/M) ∧ width M ⌊β / τ⌋₊ i * (β/M) < 2*τ := by
  let m := ⌊β / τ⌋₊
  let k := width M m i
  have hm : 0 < m := blocks_pos ht hb
  have hp : (0 : ℝ) < M := by exact_mod_cast hm.trans_le hM
  letI : NeZero m := ⟨hm.ne'⟩
  have hk := length_bounds M m k hm hM (width_eq (m := m) hM i)
  have hk₁ : (M : ℝ) ≤ 2*m*k := by exact_mod_cast hk.1
  have hk₂ : ((m : ℝ)+1)*k ≤ 2*M := by exact_mod_cast hk.2
  have hb' : 0 < β := ht.trans_le hb
  have h₁ : (m : ℝ)*τ ≤ β := (le_div_iff₀ ht).mp (Nat.floor_le (show 0 ≤ β/τ by positivity))
  have h₂ : β < ((m : ℝ)+1)*τ := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hkp : (0 : ℝ) < k := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2*m by positivity) h]
  change τ / 2 ≤ k * (β / M) ∧ (k : ℝ) * (β / M) < 2 * τ
  rw [← mul_div_assoc, le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hk₁ ht.le, mul_le_mul_of_nonneg_right h₁ hkp.le]
  · nlinarith [mul_le_mul_of_nonneg_right hk₂ ht.le, mul_lt_mul_of_pos_right h₂ hkp]

end
end PolymerGas.Activity
