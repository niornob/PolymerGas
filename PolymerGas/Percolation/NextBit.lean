import PolymerGas.Percolation.Pinned

namespace PolymerGas.Percolation
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The conditional probability that site `j` is occupied after fixing `s`. -/
def nextBit (w : (I → Bool) → ℝ) (s : Finset I) (j : I) (z : I → Bool) : ℝ :=
  mean (pinned w s z) (fun x => if x j then 1 else 0)

variable {w : (I → Bool) → ℝ} (hw : ∀ x, 0 < w x) (s : Finset I) (j : I)

include hw in
theorem nextBit_nonneg (z : I → Bool) : 0 ≤ nextBit w s j z := by
  unfold nextBit mean
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (pinned_nonneg hw s z x) (by by_cases h : x j <;> simp [h])
  · exact (pinned_total_pos hw s z).le

include hw in
theorem nextBit_le_one (z : I → Bool) : nextBit w s j z ≤ 1 := by
  unfold nextBit mean
  rw [div_le_iff₀ (pinned_total_pos hw s z)]
  simp only [one_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x j
  · simp [hx]
  · simpa [hx] using (pinned_nonneg hw s z x)

include hw in
theorem nextBit_mono
    (hl : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y)) :
    Monotone (fun z => nextBit w s j z) := by
  apply pinned_mean_mono hw hl
  · intro x
    by_cases hx : x j <;> simp [hx]
  · intro x y h
    by_cases hx : x j <;> by_cases hy : y j
    · simp [hx, hy]
    · have h' : true ≤ false := by simpa [hx, hy] using h j
      have hn : ¬ (true ≤ false) := by decide
      exact (hn h').elim
    · simp [hx, hy]
    · simp [hx, hy]

theorem nextBit_congr {z z' : I → Bool}
    (h : ∀ i ∈ s, z i = z' i) : nextBit w s j z = nextBit w s j z' := by
  have hp : pinned w s z = pinned w s z' := by
    funext x
    by_cases hx : ∀ i ∈ s, x i = z i
    · have hx' : ∀ i ∈ s, x i = z' i := by
        intro i hi
        rw [hx i hi, h i hi]
      simp only [pinned, if_pos hx, if_pos hx']
    · have hx' : ¬ ∀ i ∈ s, x i = z' i := by
        intro hc
        apply hx
        intro i hi
        rw [hc i hi, (h i hi).symm]
      simp only [pinned, if_neg hx, if_neg hx']
  simp [nextBit, hp]

end
end PolymerGas.Percolation
