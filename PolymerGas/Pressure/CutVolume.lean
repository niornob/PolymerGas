import PolymerGas.Pressure.CutCount
import PolymerGas.Pressure.PowerLoss
import PolymerGas.Pressure.AxisLoss
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Cast.Order.Field

/-! The strip and both sides of each interior cut have small relative volume. -/

namespace PolymerGas.Pressure
open Cubical
open scoped Classical
noncomputable section

variable {d L l a : ℕ} [NeZero L]

def lostVolume (d L l a : ℕ) := L^d - (L/l * (l-2*a))^d

def cutRate (d L l : ℕ) : ℝ := d * (2/(l:ℝ) + (l:ℝ)/L)

def boundaryRate (d L l : ℕ) : ℝ := d * (2/(l:ℝ) + ((L%l : ℕ):ℝ)/L)

theorem boundary_le (d L l : ℕ) (hl : 0 < l) : boundaryRate d L l ≤ cutRate d L l := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  exact add_le_add_right (div_le_div_of_nonneg_right
    (by exact_mod_cast (Nat.mod_lt L hl).le) (Nat.cast_nonneg L)) _

theorem boundary_exact (d : ℕ) {L l : ℕ} (hd : l ∣ L) :
    boundaryRate d L l = d * (2/(l:ℝ)) := by
  simp [boundaryRate,Nat.mod_eq_zero_of_dvd hd]

theorem lost_le {l a : ℕ} (hl : 2 ≤ l) (ha : a ≤ 1) (d L : ℕ) :
    lostVolume d L l a ≤ d * (2*(L/l) + L%l) * L^(d-1) := by
  have h := (Nat.mul_le_mul_left (L/l) (Nat.sub_le l (2*a))).trans (Nat.div_mul_le_self L l)
  have he : L - L/l*(l-2*a) ≤ 2*(L/l)+L%l :=
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left (L/l) (by omega : l-2 ≤ l-2*a)) L).trans
      (axis_exact hl L).le
  exact (power_loss h d).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d he))

theorem lost_relative (hl : 2 ≤ l) (ha : a ≤ 1) (d L : ℕ) [NeZero L] :
    (lostVolume d L l a : ℝ) ≤ boundaryRate d L l * (L:ℝ)^d := by
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hh : (lostVolume d L l a : ℝ) ≤
      d * (2*(((L/l : ℕ) : ℝ)) + ((L%l : ℕ):ℝ)) * (L:ℝ)^(d-1) := by
    exact_mod_cast lost_le hl ha d L
  cases d with
  | zero => simp [boundaryRate,lostVolume]
  | succ n =>
    calc
      _ ≤ _ := hh
      _ ≤ (↑(n+1 : ℕ):ℝ) * (2*((L:ℝ)/l) + ((L%l : ℕ):ℝ)) * (L:ℝ)^n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add_left (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)) _
      _ = _ := by
        rw [boundaryRate,pow_succ]
        have he : (2/(l:ℝ) + ((L%l : ℕ):ℝ)/L) * L = 2*((L:ℝ)/l) + ((L%l : ℕ):ℝ) := by
          rw [add_mul,div_mul_cancel₀ _ hL]
          ring
        rw [← he]
        ring

theorem cut_relative (hl : 2 ≤ l) (ha : a ≤ 1) (d L n : ℕ) [NeZero L] :
    ((cutCells d L l a n).card : ℝ) ≤ boundaryRate d L l * (L:ℝ)^d * d.choose n := by
  rw [cut_count,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (lost_relative hl ha d L) (by positivity)

end
end PolymerGas.Pressure
