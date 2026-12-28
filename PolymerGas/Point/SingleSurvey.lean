import PolymerGas.Point.Decisions

namespace PolymerGas.Point
open scoped Classical

theorem single_survey {X I A : Type} [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
    {P : Survey X I A} {s : Finset X} {p k : ℕ}
    (h : ∀ t ⊆ s, 1 < t.card → ∃ i, Varies P t i) (w : Within P s p k) :
    s.card ≤ records A p k := by
  let Q : Survey X Unit Unit :=
    ⟨fun _ => ∅, fun _ _ => none⟩
  have hsep : Separates P Q s := by
    intro t ht hn
    exact Or.inl (h t ht hn)
  have v : Within Q s 0 0 := by
    intro x hx
    simp [Q, successes]
  have hc := decision_count hsep w v
  simpa [records] using hc

end PolymerGas.Point
