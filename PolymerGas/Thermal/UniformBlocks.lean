import PolymerGas.Thermal.RefinedTime

namespace PolymerGas.Thermal
open Activity Cubical
noncomputable section

theorem uniform_width {b a : ℕ} [NeZero b] (i : ℕ) : width (b*a) b i = a := by
  have hb : 0 < b := NeZero.pos b
  simp [width, cut, Nat.mul_comm b a, hb]
  simp [Nat.add_mul]

theorem uniform_refined {b a n : ℕ} [NeZero b] {τ t : ℝ}
    (ht : 0 < τ) (ha : 0 < a) (hn : n+1 = b*a)
    (h : τ/2 ≤ a*t ∧ a*t ≤ 2*τ) :
    Durations b (zTime t n) (((n+1:ℕ):ℝ)*t) τ ∧
      Durations b (xTime t n) (((n+1:ℕ):ℝ)*t) τ := by
  have hb : b ≤ n+1 := by rw [hn]; exact Nat.le_mul_of_pos_right _ ha
  have ht0 : 0 ≤ t := by nlinarith
  have hwidth (j : ℕ) : width (n+1) b j = a := by rw [hn]; exact uniform_width j
  refine ⟨?_, ?_⟩
  · refine ⟨by omega, ht, ?_, ?_, ?_⟩
    · intro i
      unfold zTime
      split_ifs <;> nlinarith
    · calc
        (∑ i, zTime t n i) = ((n:ℝ)+1)*t := (duration_totals t n).1
        _ = ((n+1:ℕ):ℝ)*t := by push_cast; ring
    · intro c
      rw [(refined_sums hb c t).1]
      rw [hwidth]
      exact h
  · refine ⟨by omega, ht, ?_, ?_, ?_⟩
    · intro i
      unfold xTime
      split <;> nlinarith
    · calc
        (∑ i, xTime t n i) = ((n:ℝ)+1)*t := (duration_totals t n).2
        _ = ((n+1:ℕ):ℝ)*t := by push_cast; ring
    · intro c
      rw [(refined_sums hb c t).2]
      rw [hwidth]
      exact h

theorem uniform_plain {b a : ℕ} [NeZero b] [NeZero (b*a)] {τ t : ℝ}
    (ht : 0 < τ) (ha : 0 < a)
    (h : τ/2 ≤ a*t ∧ a*t ≤ 2*τ) :
    Durations b (fun _ : ZMod (b*a) => t) (((b*a:ℕ):ℝ)*t) τ := by
  have hb : b ≤ b*a := by exact Nat.le_mul_of_pos_right _ ha
  refine ⟨hb, ht, fun _ => by nlinarith, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  · intro c
    have hs : (∑ i ∈ slices (b*a) c, (fun _ : ZMod (b*a) => t) i) = a*t := by
      simp [slices_card, uniform_width]
    rw [hs]
    exact h

end
end PolymerGas.Thermal
