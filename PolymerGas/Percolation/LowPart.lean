import PolymerGas.Percolation.Tail
import PolymerGas.Percolation.Bonami

/-! Keep the nonconstant Walsh coefficients of degrees at most k. -/
namespace PolymerGas.Percolation
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def lowPart (k : ℕ) (f : (I → Bool) → ℝ) (x : I → Bool) :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset I => s.Nonempty ∧ s.card ≤ k),
    coeff f s * walsh s x

theorem coeff_lowPart (k : ℕ) (f : (I → Bool) → ℝ) (s : Finset I) :
    coeff (lowPart k f) s = if s.Nonempty ∧ s.card ≤ k then coeff f s else 0 := by
  let S := Finset.univ.filter (fun t : Finset I => t.Nonempty ∧ t.card ≤ k)
  have he : coeff (lowPart k f) s =
      ∑ t ∈ S, coeff f t * average (fun x => walsh t x * walsh s x) := by
    change average (fun x => lowPart k f x * walsh s x) = _
    unfold lowPart average
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum]
    ring
  rw [he]
  simp [walsh_orthogonal, S]

theorem lowPart_pair (k : ℕ) (f : (I → Bool) → ℝ) :
    average (fun x => lowPart k f x * f x) = average (fun x => lowPart k f x ^ 2) := by
  simp only [sq, ← walsh_parseval]
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_lowPart]
  split <;> simp

theorem lowPart_energy (k : ℕ) (g : (I → Bool) → ℝ) (j : I) :
    average (fun x => lowPart k (bitDiff j g) x ^ 2) = lowDegreeBitDiffEnergy g k j := by
  rw [← lowPart_pair, ← walsh_parseval]
  simp only [lowDegreeBitDiffEnergy, Finset.sum_filter, coeff_lowPart, ite_mul, zero_mul, sq]

theorem lowPart_fourth (k : ℕ) (f : (I → Bool) → ℝ) :
    average (fun x => lowPart k f x ^ 4) ≤ 9^k * (average (fun x => lowPart k f x ^ 2))^2 := by
  apply bonami
  intro t ht
  rw [coeff_lowPart] at ht
  split at ht
  · next h => exact h.2
  · contradiction

end
end PolymerGas.Percolation
