import PolymerGas.Point.Propagation

namespace PolymerGas.Point
open scoped Classical

theorem answer_count {I A : Type} [Fintype A] [DecidableEq A] (s : Finset I)
    (w : I → Option A) (a b : ℕ)
    (hn : (s.filter fun x => w x = none).card ≤ a)
    (hy : ∀ t, (s.filter fun x => w x = some t).card ≤ b) :
    s.card ≤ a + Fintype.card A * b := by
  have hcard : s.card = ∑ o : Option A, (s.filter fun x => w x = o).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := w) (t := (Finset.univ : Finset (Option A))) (by intro x hx; simp)]
  rw [hcard, Fintype.sum_option]
  have hs : (∑ t : A, (s.filter fun x => w x = some t).card) ≤ Fintype.card A * b := by
    calc
      (∑ t : A, (s.filter fun x => w x = some t).card) ≤ ∑ _t : A, b := Finset.sum_le_sum fun t _ => hy t
      _ = Fintype.card A * b := by simp
  omega

end PolymerGas.Point
