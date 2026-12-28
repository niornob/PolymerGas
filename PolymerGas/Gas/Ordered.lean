import PolymerGas.Gas.Enumeration
import PolymerGas.Gas.Affine

/-! An ordered sum represents each unordered family exactly n! times. -/

namespace PolymerGas.Gas
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

def orderTerm (f : Finset α → ℂ) (n : ℕ) (v : Fin n → α) : ℂ :=
  if Function.Injective v then f (Finset.univ.image v) else 0

theorem order_sum (f : Finset α → ℂ) (n : ℕ) :
    (Nat.factorial n : ℂ)⁻¹ * ∑ v : Fin n → α, orderTerm f n v =
      ∑ s : Finset α, if s.card = n then f s else 0 := by
  let P := fun (s : Finset α) (v : Fin n → α) =>
    Function.Injective v ∧ Finset.univ.image v = s
  have split (v : Fin n → α) :
      orderTerm f n v = ∑ s : Finset α, if P s v then f s else 0 := by
    by_cases h : Function.Injective v <;> simp [P, orderTerm, h]
  simp_rw [split]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.card = n
  · rw [if_pos h, restrict_sum (P s) (fun _ => f s), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hc : Fintype.card {v // P s v} = Nat.factorial n := enumeration_card n s h
    rw [hc, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'), one_mul]
  · have hn (v : Fin n → α) : ¬ P s v := by
      rintro ⟨hv, rfl⟩
      exact h (by rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin])
    simp [hn, h]

theorem order_zero (f : Finset α → ℂ) {n : ℕ} (h : Fintype.card α < n) (v : Fin n → α) :
    orderTerm f n v = 0 := by
  apply if_neg
  intro hv
  have := Fintype.card_le_of_injective v hv
  rw [Fintype.card_fin] at this
  exact h.not_ge this

theorem unordered_eq_ordered (f : Finset α → ℂ) :
    ∑ s, f s = ∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ * ∑ v : Fin n → α, orderTerm f n v := by
  rw [tsum_eq_sum (s := Finset.range (Fintype.card α + 1))]
  · simp_rw [order_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    have hs : s.card ∈ Finset.range (Fintype.card α + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s))
    simp [hs]
  · intro n hn
    have h : Fintype.card α < n := by
      rw [Finset.mem_range] at hn
      omega
    simp [order_zero f h]

end
end PolymerGas.Gas
