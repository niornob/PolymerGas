import PolymerGas.Percolation.Cube
import PolymerGas.Percolation.Prefix

/-! Conditional probability at a single site and averaging by bit flips. -/
namespace PolymerGas.Percolation
open Function
noncomputable section

variable {I : Type} [DecidableEq I] {w : (I → Bool) → ℝ}

def givenRest (w : (I → Bool) → ℝ) (j : I) (x : I → Bool) :=
  w (update x j true) / (w (update x j false) + w (update x j true))

theorem givenRest_mono (hw : ∀ x, 0 < w x)
    (hl : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y)) (j : I) :
    Monotone (givenRest w j) := by
  intro x y h
  have hi : update x j true ⊓ update y j false = update x j false := by
    funext i
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij, inf_eq_left.mpr (h i)]
  have hs : update x j true ⊔ update y j false = update y j true := by
    funext i
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij, sup_eq_right.mpr (h i)]
  have hh := hl (update x j true) (update y j false)
  rw [hi, hs] at hh
  unfold givenRest
  rw [div_le_div_iff₀ (add_pos (hw _) (hw _)) (add_pos (hw _) (hw _))]
  linarith

variable [Fintype I]

theorem sum_forced (w : (I → Bool) → ℝ) (j : I) (b : Bool) :
    ∑ x, w (update x j b) = 2 * ∑ x, if x j = b then w x else 0 := by
  let f (x : I → Bool) := if x j = b then w x else 0
  have he (x : I → Bool) : w (update x j b) = f x + f (bitFlip j x) := by
    have hf : bitFlip j x = update x j (!x j) := by
      funext i
      by_cases h : i = j
      · subst i
        simp [bitFlip]
      · simp [bitFlip,h]
    rw [hf]
    by_cases h : x j = b
    · subst b
      simp [f]
    · have hh : (!x j) = b := by cases hx : x j <;> cases b <;> simp_all
      simp [f, hh, h]
  simp only [he, Finset.sum_add_distrib, Equiv.sum_comp (bitFlip j) f, two_mul]
  rfl

theorem marginal_bounds (hw : ∀ x, 0 < w x) (j : I) {a b : ℝ}
    (h : ∀ x, a ≤ givenRest w j x ∧ givenRest w j x ≤ b) :
    a ≤ (∑ x, if x j then w x else 0) / ∑ x, w x ∧
      (∑ x, if x j then w x else 0) / ∑ x, w x ≤ b := by
  let s (x : I → Bool) := w (update x j false) + w (update x j true)
  have hs (x : I → Bool) : 0 < s x := add_pos (hw _) (hw _)
  have hl : a * ∑ x, s x ≤ ∑ x, w (update x j true) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => (le_div_iff₀ (hs x)).mp (h x).1
  have hu : ∑ x, w (update x j true) ≤ b * ∑ x, s x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => (div_le_iff₀ (hs x)).mp (h x).2
  have he : ∑ x, s x = 2 * ∑ x, w x := by
    unfold s
    rw [Finset.sum_add_distrib, sum_forced, sum_forced, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    cases x j <;> simp
  rw [he, sum_forced] at hl hu
  rw [le_div_iff₀ (total_pos hw), div_le_iff₀ (total_pos hw)]
  constructor <;> linarith

end
end PolymerGas.Percolation
