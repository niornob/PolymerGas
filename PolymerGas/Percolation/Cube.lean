import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace PolymerGas.Percolation

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def average (g : (I → Bool) → ℝ) : ℝ :=
  (Fintype.card (I → Bool) : ℝ)⁻¹ * ∑ x, g x

def bitFlip (j : I) : (I → Bool) ≃ (I → Bool) where
  toFun x i := if i = j then !x i else x i
  invFun := fun x i => if i = j then !x i else x i
  left_inv x := by
    funext i
    by_cases h : i = j <;> simp [h]
  right_inv x := by
    funext i
    by_cases h : i = j <;> simp [h]

def walsh (s : Finset I) (x : I → Bool) : ℝ :=
  s.prod (fun i => if x i then -1 else 1)

theorem average_bitFlip (j : I) (g : (I → Bool) → ℝ) :
    average (fun x => g ((bitFlip j) x)) = average g := by
  simp only [average]
  congr 1
  simpa using (Equiv.sum_comp (bitFlip j) g)

omit [Fintype I] in
theorem walsh_bitFlip (s : Finset I) (j : I) (x : I → Bool) :
    walsh s (bitFlip j x) = (if j ∈ s then -1 else 1) * walsh s x := by
  have h : (∏ i ∈ s, if i = j then (-1 : ℝ) else 1) =
      (if j ∈ s then -1 else 1) := by simp
  rw [← h, walsh, walsh, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hij : i = j <;> cases hx : x i <;> simp [bitFlip, hij, hx] <;> simp_all

omit [Fintype I] [DecidableEq I] in
theorem walsh_sq (s : Finset I) (x : I → Bool) : walsh s x * walsh s x = 1 := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split <;> simp

theorem walsh_orthogonal (s t : Finset I) :
    average (fun x => walsh s x * walsh t x) = if s = t then 1 else 0 := by
  by_cases h : s = t
  · subst t
    simp [average, walsh_sq]
  rw [if_neg h]
  obtain ⟨j, hj⟩ : ∃ j, ¬(j ∈ s ↔ j ∈ t) := by
    by_contra! he
    exact h (Finset.ext he)
  have hf (x : I → Bool) :
      walsh s (bitFlip j x) * walsh t (bitFlip j x) = -(walsh s x * walsh t x) := by
    rw [walsh_bitFlip, walsh_bitFlip]
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all
  have ha := average_bitFlip j (fun x => walsh s x * walsh t x)
  simp only [hf, average, Finset.sum_neg_distrib, mul_neg] at ha
  unfold average
  linarith

end PolymerGas.Percolation
