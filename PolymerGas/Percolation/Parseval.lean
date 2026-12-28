import PolymerGas.Percolation.Cube
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! Exact Walsh inversion and Parseval on the finite fair cube. -/
namespace PolymerGas.Percolation
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def coeff (g : (I → Bool) → ℝ) (s : Finset I) :=
  average (fun x => g x * walsh s x)

theorem walsh_kernel (x y : I → Bool) :
    ∑ s : Finset I, walsh s x * walsh s y =
      if x = y then (Fintype.card (I → Bool) : ℝ) else 0 := by
  by_cases h : x = y
  · subst y
    simp [walsh_sq]
  rw [if_neg h]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  let f (j : I) : ℝ := (if x j then -1 else 1) * (if y j then -1 else 1)
  have he : ∑ s : Finset I, walsh s x * walsh s y = ∏ j, (1 + f j) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    simp only [walsh, f, Finset.prod_mul_distrib]
  rw [he]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi <;> simp [f,hx,hy]

theorem walsh_inversion (g : (I → Bool) → ℝ) (x : I → Bool) :
    ∑ s : Finset I, coeff g s * walsh s x = g x := by
  simp only [coeff, average, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, walsh_kernel]
  simp [mul_ite, mul_left_comm]

theorem walsh_parseval (g h : (I → Bool) → ℝ) :
    ∑ s : Finset I, coeff g s * coeff h s = average (fun x => g x * h x) := by
  conv_lhs =>
    arg 2
    ext s
    rhs
    unfold coeff average
  simp only [mul_left_comm (coeff g _) ((Fintype.card (I → Bool) : ℝ)⁻¹),
    Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold average
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [← Finset.mul_sum]
  rw [← walsh_inversion g x]
  simp only [Finset.sum_mul, mul_assoc, mul_comm (h x)]

def bitDiff (j : I) (g : (I → Bool) → ℝ) (x : I → Bool) :=
  (g x - g (bitFlip j x)) / 2

theorem coeff_bitDiff (j : I) (g : (I → Bool) → ℝ) (s : Finset I) :
    coeff (bitDiff j g) s = if j ∈ s then coeff g s else 0 := by
  have hi (x : I → Bool) : bitFlip j (bitFlip j x) = x := (bitFlip j).left_inv x
  have ha := average_bitFlip j (fun x => g (bitFlip j x) * walsh s x)
  simp only [hi, walsh_bitFlip] at ha
  have he : coeff (bitDiff j g) s =
      (coeff g s - average (fun x => g (bitFlip j x) * walsh s x)) / 2 := by
    simp only [coeff, bitDiff, average, div_mul_eq_mul_div, sub_mul]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
    ring
  rw [he, ← ha]
  by_cases hj : j ∈ s <;> simp [hj, coeff, average, Finset.sum_neg_distrib]

def influence (g : (I → Bool) → ℝ) (j : I) :=
  average (fun x => bitDiff j g x ^ 2)

theorem influence_eq (g : (I → Bool) → ℝ) (j : I) :
    influence g j = ∑ s : Finset I, if j ∈ s then (coeff g s)^2 else 0 := by
  unfold influence
  simp only [sq, ← walsh_parseval, coeff_bitDiff]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : j ∈ s <;> simp [h]

theorem total_influence (g : (I → Bool) → ℝ) :
    ∑ j, influence g j = ∑ s : Finset I, (s.card : ℝ) * (coeff g s)^2 := by
  simp only [influence_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter]
  simp

end
end PolymerGas.Percolation
