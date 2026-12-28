import PolymerGas.Percolation.Parseval

/-! Split off one fair bit without changing the ambient coordinate type.
Both pieces forget the bit. Multiplication by its sign lowers the degree
of the difference by one. -/
namespace PolymerGas.Percolation
noncomputable section

variable {I : Type} [DecidableEq I]

def evenPart (j : I) (g : (I → Bool) → ℝ) (x : I → Bool) :=
  g x - bitDiff j g x

def oddPart (j : I) (g : (I → Bool) → ℝ) (x : I → Bool) :=
  (if x j then -1 else 1) * bitDiff j g x

variable [Fintype I]

theorem coeff_evenPart (j : I) (g : (I → Bool) → ℝ) (s : Finset I) :
    coeff (evenPart j g) s = if j ∈ s then 0 else coeff g s := by
  have he : coeff (evenPart j g) s = coeff g s - coeff (bitDiff j g) s := by
    simp only [coeff, average, evenPart, sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [he, coeff_bitDiff]
  split <;> simp

theorem coeff_oddPart (j : I) (g : (I → Bool) → ℝ) (s : Finset I) :
    coeff (oddPart j g) s = if j ∈ s then 0 else coeff g (insert j s) := by
  by_cases h : j ∈ s
  · have he : bitDiff j (oddPart j g) = 0 := by
      funext x
      have hh : bitFlip j (bitFlip j x) = x := (bitFlip j).left_inv x
      have hj : bitFlip j x j = !x j := by simp [bitFlip]
      simp only [bitDiff, oddPart, hh, hj, Pi.zero_apply]
      cases x j <;> simp <;> ring
    have ht := coeff_bitDiff j (oddPart j g) s
    rw [he, if_pos h] at ht
    rw [if_pos h, ← ht]
    simp [coeff, average]
  · rw [if_neg h]
    have he : coeff (oddPart j g) s = coeff (bitDiff j g) (insert j s) := by
      unfold coeff
      congr 1
      funext x
      simp only [walsh, Finset.prod_insert h, oddPart]
      ring
    rw [he, coeff_bitDiff, if_pos (Finset.mem_insert_self _ _)]

theorem split_average (j : I) (g : (I → Bool) → ℝ) (φ : ℝ → ℝ) :
    average (fun x => (φ (evenPart j g x + oddPart j g x) +
      φ (evenPart j g x - oddPart j g x)) / 2) = average (fun x => φ (g x)) := by
  have hp (x : I → Bool) :
      φ (evenPart j g x + oddPart j g x) + φ (evenPart j g x - oddPart j g x) =
        φ (g x) + φ (g (bitFlip j x)) := by
    unfold evenPart oddPart bitDiff
    cases h : x j <;> simp <;> ring_nf
  simp only [hp]
  have ha := average_bitFlip j (fun x => φ (g x))
  simp only [average, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib] at ha ⊢
  linarith

theorem split_second (j : I) (g : (I → Bool) → ℝ) :
    average (fun x => evenPart j g x ^ 2) + average (fun x => oddPart j g x ^ 2) =
      average (fun x => g x ^ 2) := by
  rw [← split_average j g (fun a => a ^ 2)]
  unfold average
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

end
end PolymerGas.Percolation
