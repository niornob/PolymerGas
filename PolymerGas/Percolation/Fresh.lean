import PolymerGas.Percolation.Sampling

/-! A fresh block can replace an existing block under the uniform law.
The same remaining blocks can then be used for both values of the bit. -/
namespace PolymerGas.Percolation
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}

def blockMean (f : (I → Fin r → Bool) → ℝ) :=
  (Fintype.card (I → Fin r → Bool) : ℝ)⁻¹ * ∑ u, f u

theorem blockMean_const (a : ℝ) :
    blockMean (fun _ : I → Fin r → Bool => a) = a := by
  have h : (Fintype.card (I → Fin r → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [blockMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ h]

theorem redraw (j : I) (f : (I → Fin r → Bool) → ℝ) :
    blockMean f = blockMean (fun u => average (fun b => f (Function.update u j b))) := by
  let swap : ((I → Fin r → Bool) × (Fin r → Bool)) → ((I → Fin r → Bool) × (Fin r → Bool)) :=
    fun a => (Function.update a.1 j a.2, a.1 j)
  have hs : Function.Involutive swap := by
    rintro ⟨u,b⟩
    simp [swap]
  have he := Equiv.sum_comp hs.toPerm (fun a => f a.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  have hm : (Fintype.card (Fin r → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold blockMean average
  rw [← Finset.mul_sum, show (∑ u, ∑ b, f (Function.update u j b)) =
    ∑ u, ∑ _ : Fin r → Bool, f u from he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    inv_mul_cancel_left₀ hm]

theorem draw_mass {q : ℝ} (hq : q ≤ 1) (e : Bool) :
    average (fun b : Fin r → Bool => if draw r q b = e then 1 else 0) =
    if e then rounded r q else 1 - rounded r q := by
  cases e
  · have he (b : Fin r → Bool) : (if draw r q b = false then (1:ℝ) else 0) =
        1 - (if draw r q b then 1 else 0) := by cases draw r q b <;> simp
    simp only [he, Bool.false_eq_true, if_false, ← average_draw r hq]
    have hm : (Fintype.card (Fin r → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [average, average, Finset.sum_sub_distrib, mul_sub, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hm]
  · exact average_draw r hq

variable {w : (I → Bool) → ℝ}

theorem sample_update (u : I → Fin r → Bool) (b : Fin r → Bool) (l : List I)
    (s : Finset I) (z : I → Bool) {j : I} (hj : j ∉ l) :
    sample w r (Function.update u j b) l s z = sample w r u l s z := by
  induction l generalizing s z with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons, not_or] at hj
    rw [sample, sample, Function.update_of_ne (Ne.symm hj.1), ih _ _ hj.2]

end
end PolymerGas.Percolation
