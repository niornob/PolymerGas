import PolymerGas.Percolation.Prefix
import Mathlib.Tactic.FieldSimp

/-! Partial conditioning on an arbitrary set of fixed bits.
Keep incompatible configurations in the cube with zero weight. -/
namespace PolymerGas.Percolation
open scoped Classical
noncomputable section

variable {I : Type} {w : (I → Bool) → ℝ}

def pinned (w : (I → Bool) → ℝ) (s : Finset I) (z x : I → Bool) :=
  if ∀ i ∈ s, x i = z i then w x else 0

theorem pinned_empty (w : (I → Bool) → ℝ) (z : I → Bool) :
    pinned w ∅ z = w := by
  funext x
  simp [pinned]

variable (hw : ∀ x, 0 < w x)
  (hl : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y)) (s : Finset I)

include hw in
theorem pinned_nonneg (z : I → Bool) : 0 ≤ pinned w s z := by
  intro x
  unfold pinned
  split
  · exact (hw _).le
  · exact le_rfl

include hw hl in
theorem pinned_cross {z v : I → Bool} (h : z ≤ v) (x y : I → Bool) :
    pinned w s z x * pinned w s v y ≤ pinned w s z (x ⊓ y) * pinned w s v (x ⊔ y) := by
  by_cases hx : ∀ i ∈ s, x i = z i
  · by_cases hy : ∀ i ∈ s, y i = v i
    · have hi : ∀ i ∈ s, (x ⊓ y) i = z i := fun i hs => by
        rw [Pi.inf_apply, hx i hs, hy i hs, inf_eq_left.mpr (h i)]
      have hu : ∀ i ∈ s, (x ⊔ y) i = v i := fun i hs => by
        rw [Pi.sup_apply, hx i hs, hy i hs, sup_eq_right.mpr (h i)]
      simpa only [pinned, if_pos hx, if_pos hy, if_pos hi, if_pos hu] using hl x y
    · rw [show pinned w s v y = 0 from if_neg hy, mul_zero]
      exact mul_nonneg (pinned_nonneg hw s z _) (pinned_nonneg hw s v _)
  · rw [show pinned w s z x = 0 from if_neg hx, zero_mul]
    exact mul_nonneg (pinned_nonneg hw s z _) (pinned_nonneg hw s v _)

variable [Fintype I] [DecidableEq I]

include hw in
theorem pinned_total_pos (z : I → Bool) : 0 < ∑ x, pinned w s z x := by
  apply Finset.sum_pos' (fun x _ => pinned_nonneg hw s z x)
  exact ⟨z, Finset.mem_univ _, by simpa [pinned] using hw z⟩

include hw hl in
theorem pinned_mean_mono (f : (I → Bool) → ℝ) (hf : 0 ≤ f) (hm : Monotone f) :
    Monotone (fun z => mean (pinned w s z) f) := by
  intro z v h
  dsimp only [mean]
  rw [div_le_div_iff₀ (pinned_total_pos hw s z) (pinned_total_pos hw s v),
    mul_comm (∑ i, pinned w s v i * f i)]
  have hz := pinned_nonneg hw s z
  have hv := pinned_nonneg hw s v
  apply four_functions_theorem_univ _ _ _ _
    (fun i => mul_nonneg (hz i) (hf i)) hv hz (fun i => mul_nonneg (hv i) (hf i))
  intro i j
  rw [mul_right_comm, ← mul_assoc]
  exact mul_le_mul (pinned_cross hw hl s h i j) (hm le_sup_left) (hf i)
    (mul_nonneg (hz _) (hv _))

include hw hl in
theorem pinned_fkg (z : I → Bool) (f g : (I → Bool) → ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hm : Monotone f) (hn : Monotone g) :
    mean (pinned w s z) f * mean (pinned w s z) g ≤
      mean (pinned w s z) (fun x => f x * g x) := by
  have hp := pinned_total_pos hw s z
  have he := fkg f g (pinned w s z) (pinned_nonneg hw s z) hf hg hm hn
    (pinned_cross hw hl s le_rfl)
  unfold mean
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hp hp), ← mul_assoc,
    div_mul_cancel₀ _ hp.ne', mul_comm (∑ x, pinned w s z x * (f x * g x))]
  exact he

end
end PolymerGas.Percolation
