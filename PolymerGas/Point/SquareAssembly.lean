import PolymerGas.Point.SquareFamilies
import PolymerGas.Point.SquareMarks

/-! For a separated family, each occupied site has exactly one contributor to the sum of marks. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y : Profile N 2 L} {i j : TorusSite 2 L}
variable {S : Finset (SquareLabel N L)} {a : SquareLabel N L}

def squareAssemble (S : Finset (SquareLabel N L)) :=
  squareRead (∑ a ∈ S, squareMark a.val)

theorem square_sum_at (h : SquareSeparated S) (ha : a ∈ S)
    (hi : squareMark a.val i ≠ 0) :
    (∑ b ∈ S, squareMark b.val) i = squareMark a.val i := by
  rw [Finset.sum_apply]
  refine Finset.sum_eq_single_of_mem a ha fun b hb hn => ?_
  by_contra hh
  exact (square_mark_apart.mp (h b hb a ha hn)) i i hh hi ((squareGraph L).self _)

theorem square_contributor (hi : (∑ b ∈ S, squareMark b.val) i ≠ 0) :
    ∃ a ∈ S, squareMark a.val i ≠ 0 := by
  by_contra hn
  push Not at hn
  exact hi (by rw [Finset.sum_apply]; exact Finset.sum_eq_zero hn)

theorem square_assemble_mark (h : SquareSeparated S) :
    squareMark (squareAssemble S) = ∑ a ∈ S, squareMark a.val := by
  refine square_read_exact _ fun i => ?_
  by_cases hi : (∑ b ∈ S, squareMark b.val) i = 0
  · exact ⟨squareEmpty N L,by rw [square_empty_mark]; exact hi⟩
  · obtain ⟨a,ha,hh⟩ := square_contributor hi
    exact ⟨a.val,square_sum_at h ha hh⟩

theorem square_assemble_empty : squareAssemble (∅ : Finset (SquareLabel N L)) = squareEmpty N L := by
  apply square_mark_injective
  rw [square_assemble_mark (by simp [SquareSeparated]),Finset.sum_empty,square_empty_mark]

def squareAdd (x y : Profile N 2 L) :=
  squareRead (squareMark x + squareMark y)

theorem square_assemble_insert (h : SquareSeparated S) (ha : a ∉ S) :
    squareAssemble (insert a S) = squareAdd a.val (squareAssemble S) := by
  rw [squareAdd,square_assemble_mark h]
  unfold squareAssemble
  rw [Finset.sum_insert ha]

theorem square_assemble_apart (h : SquareSeparated S)
    (ha : ∀ b ∈ S, SquareApart b.val a.val) : SquareApart a.val (squareAssemble S) := by
  rw [square_mark_apart,square_assemble_mark h]
  intro i j hi hj hm
  obtain ⟨b,hb,hx⟩ := square_contributor hj
  exact square_mark_apart.mp (square_apart_symm (ha b hb)) i j hi hx hm

end
end PolymerGas.Point
