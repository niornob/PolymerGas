import PolymerGas.Point.Survey

/-! In a branch, a query always consumes one position. Only a colored answer consumes a success. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {X I A : Type} [DecidableEq I] {P : Survey X I A} {s : Finset X} {p k : ℕ} {i : I}

omit [DecidableEq I] in
theorem within_le (w : Within P s p k) (hs : s.Nonempty) : k ≤ p := by
  obtain ⟨x,hx⟩ := hs
  rw [← (w x hx).2]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (w x hx).1

omit [DecidableEq I] in
theorem varies_pos (w : Within P s p k) (h : Varies P s i) : 0 < k ∧ 0 < p := by
  obtain ⟨hi,x,hx,y,hy,hd⟩ := h
  have hh (z) (hz : z ∈ s) (ha : P.answer z i ≠ none) : 0 < k := by
    rw [← (w z hz).2]
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi z hz,ha⟩⟩
  have hk : 0 < k := by
    by_cases hn : P.answer x i = none
    · exact hh y hy (fun he => hd (hn.trans he.symm))
    · exact hh x hx hn
  exact ⟨hk,hk.trans_le (within_le w ⟨x,hx⟩)⟩

theorem within_no [DecidableEq A] (w : Within P s (p+1) k) (h : Varies P s i) :
    Within (removeQuery P i) (s.filter fun x => P.answer x i = none) p k := by
  intro x hx
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  have ha := w x hx
  constructor
  · change ((P.pool x).erase i).card ≤ p
    rw [Finset.card_erase_of_mem (h.1 x hx)]
    omega
  · have hn : i ∉ successes P x := fun hi => (Finset.mem_filter.mp hi).2 hx'
    rw [successes_remove,Finset.erase_eq_of_notMem hn,ha.2]

theorem within_yes [DecidableEq A] (w : Within P s (p+1) (k+1)) (h : Varies P s i) (a : A) :
    Within (removeQuery P i) (s.filter fun x => P.answer x i = some a) p k := by
  intro x hx
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  have ha := w x hx
  constructor
  · change ((P.pool x).erase i).card ≤ p
    rw [Finset.card_erase_of_mem (h.1 x hx)]
    omega
  · have hi : i ∈ successes P x := Finset.mem_filter.mpr ⟨h.1 x hx,by rw [hx']; simp⟩
    rw [successes_remove,Finset.card_erase_of_mem hi,ha.2,Nat.add_sub_cancel]

end
end PolymerGas.Point
