import PolymerGas.Percolation.Split
import PolymerGas.Percolation.Moment

/-! Bonami's fourth moment inequality for arbitrary finite fair cubes.
The induction removes one coordinate from the allowed Walsh support. -/
namespace PolymerGas.Percolation
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def degreeWithin (g : (I → Bool) → ℝ) (s : Finset I) (k : ℕ) : Prop :=
  ∀ t, coeff g t ≠ 0 → t ⊆ s ∧ t.card ≤ k

theorem fourth_constant (g : (I → Bool) → ℝ) (k : ℕ)
    (h : ∀ t, coeff g t ≠ 0 → t = ∅) :
    average (fun x => g x ^ 4) ≤ 9^k * (average (fun x => g x ^ 2))^2 := by
  have he : g = fun _ => coeff g ∅ := by
    funext x
    rw [← walsh_inversion g x, Finset.sum_eq_single ∅]
    · simp [walsh]
    · intro t _ ht
      rw [show coeff g t = 0 by by_contra hc; exact ht (h t hc), zero_mul]
    · simp
  have hav (r : ℝ) : average (fun _ : I → Bool => r) = r := by
    have hn : (Fintype.card (I → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]
  change average (fun x => g x ^ 4) ≤ _
  conv_lhs => arg 1; ext x; rw [he]
  conv_rhs => rhs; lhs; arg 1; ext x; rw [he]
  rw [hav, hav, ← pow_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

theorem bonami_within (s : Finset I) (g : (I → Bool) → ℝ) (k : ℕ)
    (h : degreeWithin g s k) :
    average (fun x => g x ^ 4) ≤ 9^k * (average (fun x => g x ^ 2))^2 := by
  induction s using Finset.induction_on generalizing g k with
  | empty =>
    exact fourth_constant g k (fun t ht => Finset.subset_empty.mp (h t ht).1)
  | @insert j s hj ih =>
    cases k with
    | zero =>
      exact fourth_constant g 0 (fun t ht => Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h t ht).2))
    | succ k =>
      have hf : degreeWithin (evenPart j g) s (k+1) := by
        intro t ht
        rw [coeff_evenPart] at ht
        split at ht
        · contradiction
        · next hn =>
          obtain ⟨hs,hk⟩ := h t ht
          exact ⟨fun i hi => (Finset.mem_insert.mp (hs hi)).resolve_left
            (fun he => hn (he ▸ hi)),hk⟩
      have hh : degreeWithin (oddPart j g) s k := by
        intro t ht
        rw [coeff_oddPart] at ht
        split at ht
        · contradiction
        · next hn =>
          obtain ⟨hs,hk⟩ := h (insert j t) ht
          rw [Finset.card_insert_of_notMem hn] at hk
          exact ⟨fun i hi => (Finset.mem_insert.mp (hs (Finset.mem_insert_of_mem hi))).resolve_left
            (fun he => hn (he ▸ hi)), Nat.le_of_succ_le_succ hk⟩
      have hm := fourth_mix_bound k _ _ (ih _ _ hf) (ih _ _ hh)
      rw [split_second] at hm
      rw [← split_average j g (fun a => a ^ 4)]
      exact hm

theorem bonami (g : (I → Bool) → ℝ) (k : ℕ)
    (h : ∀ t, coeff g t ≠ 0 → t.card ≤ k) :
    average (fun x => g x ^ 4) ≤ 9^k * (average (fun x => g x ^ 2))^2 :=
  bonami_within Finset.univ g k (fun t ht => ⟨Finset.subset_univ t,h t ht⟩)

end
end PolymerGas.Percolation
