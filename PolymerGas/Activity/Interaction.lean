import PolymerGas.Activity.Hits
import PolymerGas.Activity.Layer

/-! A single species uses at most half the KP budget of the test support.
Only the nonzero terms must be assigned a root. -/

namespace PolymerGas.Activity
open Cubical
open scoped Classical
noncomputable section

variable {I : Type} {D L m : ℕ} [NeZero L] [NeZero m] {p q : ℤ}
    (U : I → Finset (Site D L q m)) (z : I → ℂ) {b : ℝ} (A : Finset (Site D L p m))

def major (D : ℕ) (b : ℝ) (n : ℕ) :=
  hitFactor D * (1 + ((n : ℝ)+1))^(D+1) * growth D ^ n * (b * Real.exp 1 ^ 2) ^ (n+1)

theorem layer_budget (q : ℤ) (n : ℕ) (hb : 0 < b) :
    2 * (candidates q (n+1) A).card * (growth D ^ n * b ^ (n+1)) *
      Real.exp (2 * ((n : ℝ)+1)) ≤ A.card / 2 * major D b n := by
  have hc : ((candidates q (n+1) A).card : ℝ) ≤ A.card * (capacity D (n+1) : ℝ) := by
    exact_mod_cast candidates_card q (n+1) A
  have hg : 0 ≤ growth D := by unfold growth; positivity
  have he : Real.exp (2 * ((n : ℝ)+1)) = (Real.exp 1 ^ 2) ^ (n+1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)) (by positivity)) ?_
  have hd : (capacity D (n+1) : ℝ) = hitFactor D * (1 + ((n : ℝ)+1))^(D+1) / 8 := by
    rw [capacity,hitFactor]
    push_cast
    rw [mul_pow]
    ring
  rw [hd]
  have hp : 0 ≤ major D b n := by unfold major hitFactor; positivity
  refine le_trans (b := A.card / 4 * major D b n) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) A.card]) hp)
  rw [major, mul_pow b]
  ring

theorem interaction_sum (h : RootBound U z D b) (hb : 0 < b) (ht : b ≤ threshold D)
    (S : Finset I) (w : I → ℝ) (hw : ∀ i ∈ S, w i ≤ 2)
    (hr : ∀ i ∈ S, w i ≠ 0 → Reaches A (U i)) :
    (∑ i ∈ S, w i * ‖z i‖ * Real.exp (2 * (U i).card)) ≤ A.card / 2 := by
  let V := S.filter fun i => w i ≠ 0
  have he : (∑ i ∈ V, w i * ‖z i‖ * Real.exp (2 * (U i).card)) =
      ∑ i ∈ S, w i * ‖z i‖ * Real.exp (2 * (U i).card) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn => ?_
    have hz : w i = 0 := by simpa [V,hi] using hn
    rw [hz,zero_mul,zero_mul]
  have hv (i) (hi : i ∈ V) := hr i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  rw [← he]
  refine (by_size U V (fun n => A.card / 2 * major D b n) (fun i hi => ?_) ?_).trans ?_
  · obtain ⟨a,ha,_⟩ := hv i hi
    exact ⟨a,ha⟩
  · intro n T sub hs
    have hc := layer_sum U z D b h T (candidates q (n+1) A) (n+1) (by omega) hs
      (fun i hi => by
        obtain ⟨a,ha,he⟩ := hv i (sub hi)
        rw [hs i hi] at he
        exact ⟨a,ha,he⟩)
    rw [Nat.add_sub_cancel] at hc
    calc
      _ ≤ ∑ i ∈ T, 2 * ‖z i‖ * Real.exp (2 * ((n : ℝ)+1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [hs i hi,Nat.cast_succ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hw i (Finset.mem_filter.mp (sub hi)).1) (norm_nonneg _)) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (by norm_num)) (Real.exp_pos _).le) ?_
        rw [← mul_assoc]
        exact layer_budget A q n hb
  · rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) (scalar_kp D b hb ht _)

end
end PolymerGas.Activity
