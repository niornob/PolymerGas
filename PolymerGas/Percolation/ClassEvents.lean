import PolymerGas.Percolation.Derivative

/-! Finite union and intersection bounds for a family of increasing events. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

theorem event_witness {I V : Type} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (A : I → Prop) (B : V → I → Prop) (s : Finset V)
    (h : ∀ i, A i → ∃ v ∈ s, B v i) (hs : s.Nonempty) :
    ∃ v ∈ s, event w A / s.card ≤ event w (B v) := by
  have hu : event w A ≤ ∑ v ∈ s, event w (B v) := by
    unfold event
    rw [Finset.sum_comm (s := s)]
    apply Finset.sum_le_sum
    intro i _
    have hn (v) (_ : v ∈ s) : 0 ≤ if B v i then w i else 0 := by split <;> simp [hw]
    by_cases ha : A i
    · obtain ⟨v,hv,hb⟩ := h i ha
      rw [if_pos ha]
      exact le_trans (le_of_eq (if_pos hb).symm) (Finset.single_le_sum hn hv)
    · rw [if_neg ha]
      exact Finset.sum_nonneg hn
  have hp : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hs)).ne'
  apply Finset.exists_le_of_sum_le hs
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hp]
  exact hu

variable {N : ℕ} [Fact N.Prime] (X : Cellular (ZMod N)) (p : ℕ) (u : ℝ)
local notation "μ" => oddsLaw u X p

theorem event_and (A B : OpenSet X p → Prop)
    (ha : ∀ {x y}, x ≤ y → A x → A y) (hb : ∀ {x y}, x ≤ y → B x → B y) :
    event (μ) A * event (μ) B ≤ event (μ) (fun x => A x ∧ B x) := by
  have hn (C : OpenSet X p → Prop) : 0 ≤ eventBit C := by
    intro x
    change 0 ≤ if C x then (1:ℝ) else 0
    split <;> norm_num
  have h := oddsLaw_fkg X p u _ _ (hn A) (hn B) (eventBit_mono ha) (eventBit_mono hb)
  have he (x) : eventBit A x * eventBit B x = eventBit (fun z => A z ∧ B z) x := by
    by_cases hx : A x <;> simp [eventBit,hx]
  simp_rw [he] at h
  have hev (C : OpenSet X p → Prop) : event (μ) C = ∑ x, (μ) x * eventBit C x := by
    simp [event, eventBit]
  rw [hev, hev, hev]
  exact h

theorem event_intersections {V : Type} (B : V → OpenSet X p → Prop)
    (hb : ∀ v {x y}, x ≤ y → B v x → B v y) {c : ℝ} (hc : 0 ≤ c)
    (s : Finset V) (h : ∀ v ∈ s, c ≤ event (μ) (B v)) :
    c ^ s.card ≤ event (μ) (fun x => ∀ v ∈ s, B v x) := by
  induction s using Finset.induction_on with
  | empty => simp [event, oddsLaw_total]
  | @insert v s hv ih =>
    have he : (fun x => ∀ t ∈ insert v s, B t x) =
        (fun x => (∀ t ∈ s, B t x) ∧ B v x) := by
      funext x
      simp [and_comm]
    rw [he, Finset.card_insert_of_notMem hv, pow_succ]
    apply le_trans _ (event_and X p u _ _ (fun hxy hx t ht => hb t hxy (hx t ht)) (hb v))
    exact mul_le_mul (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))
      (h v (Finset.mem_insert_self _ _)) hc (event_nonneg (fun _ => (oddsLaw_pos _ _ _ _).le) _)

end
end PolymerGas.Gauge
