import PolymerGas.Activity.Duration

/-! Bound the allowed trajectories on one spatial column after fixing all
horizontal histories. An untouched column without retained sites is pinned.
Only columns incident in block zero need a convexity allowance. -/

namespace PolymerGas.Activity
noncomputable section

variable {M m N : ℕ} [NeZero M] [NeZero m] [NeZero N] {β τ J Jmin : ℝ}
    {d : Bool} {D R : Finset (ZMod m)} {t : ZMod M → ℝ}
    (S : Finset (ZMod M → ZMod N))

def allowance (N : ℕ) (β Jmin : ℝ) := 1 + ((N : ℝ)-1) * Real.exp (-β * Jmin)

theorem allowance_one (N : ℕ) [NeZero N] (β Jmin : ℝ) : 1 ≤ allowance N β Jmin := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.exp_pos _).le)

omit [NeZero N] in
theorem initial_inj (h : ∀ x ∈ S, ∀ y ∈ S, step d x = step d y) :
    Set.InjOn (fun x => x 0) (↑S : Set (ZMod M → ZMod N)) := by
  intro x hx y hy he
  change x 0 = y 0 at he
  funext i
  rw [same_updates (h x hx y hy) i, he, add_sub_cancel]

theorem column_average (ht : Durations m t β τ) (hb : 0 < β) (hJ : Jmin ≤ J)
    (h : ∀ x ∈ S, ∀ y ∈ S, step d x = step d y) :
    (∑ x ∈ S, cost t J x) ≤ allowance N β Jmin := by
  rcases S.eq_empty_or_nonempty with h0|⟨y,hy⟩
  · rw [h0, Finset.sum_empty]
    exact zero_le_one.trans (allowance_one N β Jmin)
  let u := fun i => y i - y 0
  calc
    _ = ∑ a ∈ S.image (fun x => x 0), cost t J (fun i => a + u i) := by
      rw [Finset.sum_image (initial_inj S h)]
      apply Finset.sum_congr rfl
      intro x hx
      exact congrArg (cost t J) (funext (same_updates (h x hx y hy)))
    _ ≤ ∑ a : ZMod N, cost t J (fun i => a + u i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        (Real.exp_pos _).le
    _ ≤ _ := by
      have hh := free_column t u β J Jmin hb ht.nonneg ht.total hJ
      simp only [vertical_eq, vertical_norm, ← Real.exp_sum, ← Finset.mul_sum] at hh
      exact hh

theorem column_mass (ht : Durations m t β τ) (hb : 0 < β) (hj : 0 ≤ Jmin) (hJ : Jmin ≤ J)
    (h : ∀ x ∈ S, ∀ y ∈ S, step d x = step d y)
    (hf : ∀ x ∈ S, Matches d D R x) :
    (∑ x ∈ S, cost t J x) ≤
      (N * Real.exp (-Jmin * τ/2)) ^ R.card * (if 0 ∈ D then allowance N β Jmin else 1) := by
  have ht' : (∑ x ∈ S, cost t J x) ≤ S.card * Real.exp (-Jmin * τ/2) ^ R.card := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := S) (fun x hx => cost_bound ht (hf x hx) hj hJ)
  have hc := Finset.card_image_of_injOn (initial_inj S h)
  rcases R.eq_empty_or_nonempty with h0|hne
  · subst R
    simp only [Finset.card_empty, pow_zero, mul_one, one_mul] at ht' ⊢
    split
    · exact column_average S ht hb hJ h
    · rename_i hD
      have sub : S.image (fun x => x 0) ⊆ {(0 : ZMod N)} := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_singleton.mpr (quiet_zero ht.blocks (hf x hx) hD)
      have hh := Finset.card_le_card sub
      rw [hc, Finset.card_singleton] at hh
      exact ht'.trans (by exact_mod_cast hh)
  · have hs : S.card ≤ N := by
      rw [← hc]
      exact (Finset.card_le_univ _).trans_eq (ZMod.card N)
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
    have hpow : (S.card : ℝ) ≤ (N : ℝ) ^ R.card :=
      (show (S.card : ℝ) ≤ N by exact_mod_cast hs).trans
        (le_self_pow₀ hn (Finset.card_pos.mpr hne).ne')
    rw [mul_pow]
    refine ht'.trans ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_)
    apply le_mul_of_one_le_right (by positivity)
    split
    · exact allowance_one N β Jmin
    · exact le_rfl

end
end PolymerGas.Activity
