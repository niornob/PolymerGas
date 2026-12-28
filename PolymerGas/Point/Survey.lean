import PolymerGas.Point.Propagation

/-! Available questions may depend on the unknown object. A distinguishing query must be available to every remaining candidate. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {X I J A B : Type} [DecidableEq I] [DecidableEq J]

structure Survey (X I A : Type) where
  pool : X → Finset I
  answer : X → I → Option A

def successes (P : Survey X I A) (x : X) :=
  (P.pool x).filter fun i => P.answer x i ≠ none

def Within (P : Survey X I A) (s : Finset X) (p k : ℕ) :=
  ∀ x ∈ s, (P.pool x).card ≤ p ∧ (successes P x).card = k

def Varies (P : Survey X I A) (s : Finset X) (i : I) :=
  (∀ x ∈ s, i ∈ P.pool x) ∧ ∃ x ∈ s, ∃ y ∈ s, P.answer x i ≠ P.answer y i

def Separates (P : Survey X I A) (Q : Survey X J B) (s : Finset X) :=
  ∀ t ⊆ s, 1 < t.card → (∃ i, Varies P t i) ∨ ∃ j, Varies Q t j

def removeQuery (P : Survey X I A) (i : I) : Survey X I A :=
  ⟨fun x => (P.pool x).erase i, P.answer⟩

omit [DecidableEq I] [DecidableEq J] in
theorem separates_swap {P : Survey X I A} {Q : Survey X J B} {s : Finset X}
    (h : Separates P Q s) : Separates Q P s :=
  fun t ht hn => (h t ht hn).symm

omit [DecidableEq J] in
theorem separates_fiber {P : Survey X I A} {Q : Survey X J B} {s : Finset X}
    (h : Separates P Q s) (i : I) (a : Option A) [DecidablePred (fun x => P.answer x i = a)] :
    Separates (removeQuery P i) Q (s.filter fun x => P.answer x i = a) := by
  intro t ht hn
  rcases h t (ht.trans (Finset.filter_subset _ _)) hn with ⟨j,hj,x,hx,y,hy,hd⟩ | he
  · have hne : j ≠ i := by
      rintro rfl
      exact hd ((Finset.mem_filter.mp (ht hx)).2.trans (Finset.mem_filter.mp (ht hy)).2.symm)
    exact .inl ⟨j,fun z hz => Finset.mem_erase.mpr ⟨hne,hj z hz⟩,x,hx,y,hy,hd⟩
  · exact .inr he

omit [DecidableEq I] [DecidableEq J] in
theorem within_subset {P : Survey X I A} {s t : Finset X} {p k : ℕ}
    (h : Within P s p k) (ht : t ⊆ s) : Within P t p k :=
  fun x hx => h x (ht hx)

omit [DecidableEq J] in
theorem successes_remove (P : Survey X I A) (i : I) (x : X) :
    successes (removeQuery P i) x = (successes P x).erase i := by
  ext j
  simp [successes,removeQuery,and_assoc]

end
end PolymerGas.Point
