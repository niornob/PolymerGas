import PolymerGas.Point.RootCount

namespace PolymerGas.Point
open scoped Classical

/-- A nonempty predicate with a natural-number bound has a greatest witness. -/
theorem bounded_maximum (P : ℕ → Prop) (h0 : P 0) (B : ℕ) (hb : ∀ n, P n → n ≤ B) :
    ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  let s : Finset ℕ := (Finset.range (B + 1)).filter P
  have hs : s.Nonempty := by
    refine ⟨0, ?_⟩
    simp [s, h0]
  let m := s.max' hs
  refine ⟨m, ?_, ?_⟩
  · have hm : m ∈ s := Finset.max'_mem s hs
    exact (Finset.mem_filter.mp hm).2
  · intro n hn
    apply Finset.le_max' s n
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hb n hn))
    · exact hn

end PolymerGas.Point
