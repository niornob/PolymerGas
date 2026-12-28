import PolymerGas.Point.TopFactor

/-! An insertion law determines the entire partition sum. No cancellation of the possibly vanishing empty coefficient is required. -/

namespace PolymerGas.Point
open Gas Cluster
open scoped Classical
noncomputable section

variable {P : Type} [DecidableEq P] (ζ : P → P → ℂ) (z : P → ℂ) (W : Finset P → ℂ)

theorem insert_tuple (h : ∀ s x, x ∉ s → W (insert x s) =
      W s * z x * ∏ y ∈ s, (1 + ζ y x)) {n : ℕ} (u : Fin n → P) (hu : Function.Injective u)
    (t : Finset (Fin n)) :
    W (t.image u) = W ∅ * ((∏ i ∈ t, z (u i)) * factor ζ u t) := by
  induction t using Finset.induction_on_max with
  | h0 => simp [factor_pairs]
  | step a s ha ih =>
    have hn : a ∉ s := fun he => lt_irrefl _ (ha _ he)
    have hne : u a ∉ s.image u := by
      intro hx
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hx
      exact hn (hu he ▸ hi)
    rw [Finset.image_insert,h _ _ hne,ih,Finset.prod_image hu.injOn,Finset.prod_insert hn,
      top_factor ζ u s a ha]
    ring

theorem insert_partition [Fintype P] (hd : ∀ x, ζ x x = -1)
    (h : ∀ s x, x ∉ s → W (insert x s) = W s * z x * ∏ y ∈ s, (1 + ζ y x)) :
    ∑ s, W s = W ∅ * partition ζ z := by
  rw [unordered_eq_ordered,partition_finite ζ z hd]
  rw [tsum_eq_sum (s := Finset.range (Fintype.card P + 1)),Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [partitionCoeff,allSum,mul_left_comm,Finset.mul_sum _ _ (W ∅)]
    refine congrArg ((n.factorial:ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun u _ => ?_)
    by_cases hu : Function.Injective u
    · rw [orderTerm,if_pos hu,allWeight]
      exact insert_tuple ζ z W h u hu _
    · have hn : ¬ Set.InjOn u (Finset.univ : Finset (Fin n)) :=
        fun e => hu (fun i j he => @e i (by simp) j (by simp) he)
      rw [orderTerm,if_neg hu,allWeight,repeat_zero ζ hd u _ hn,mul_zero,mul_zero]
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [Finset.sum_eq_zero (fun u _ => order_zero W (by omega : Fintype.card P < n) u),mul_zero]

end
end PolymerGas.Point
