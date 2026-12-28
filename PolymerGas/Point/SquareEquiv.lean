import PolymerGas.Point.SquareAssembly
import PolymerGas.Point.SquarePieces

/-! Profiles correspond bijectively to unordered separated families, including the empty family. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y : Profile N 2 L} {i j : TorusSite 2 L}
variable {S : Finset (SquareLabel N L)} {a : SquareLabel N L}

theorem square_assemble_parts (x : Profile N 2 L) : squareAssemble (squareParts x) = x := by
  apply square_mark_injective
  rw [square_assemble_mark (square_parts_separated x)]
  funext i
  by_cases hi : i ∈ footprint x
  · let a : SquareLabel N L := ⟨squarePiece x i,i,square_piece_root hi⟩
    have ha : a ∈ squareParts x := (square_parts_mem a).mpr ⟨i,hi,rfl⟩
    have he : squareMark a.val i = squareMark x i := by
      change squareMark (squarePiece x i) i = _
      rw [square_piece_mark,Contact.piece_self]
    exact (square_sum_at (square_parts_separated x) ha
      (he.symm ▸ square_mark_ne.mpr hi : squareMark a.val i ≠ 0)).trans he
  · have hh : squareMark x i = 0 := by_contra fun hn => hi (square_mark_ne.mp hn)
    rw [hh,Finset.sum_apply]
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨j,_,hj⟩ := (square_parts_mem a).mp ha
    rw [← hj,square_piece_mark]
    exact by_contra fun hn => (Contact.piece_ne.mp hn).2 hh

theorem square_member_piece (h : SquareSeparated S) (ha : a ∈ S)
    (hi : squareMark a.val i ≠ 0) : squarePiece (squareAssemble S) i = a.val := by
  apply square_mark_injective
  rw [square_piece_mark,square_assemble_mark h]
  refine Contact.piece_unique (square_connected a) hi (fun _ hj => square_sum_at h ha hj) ?_
  intro j k hj hk hm
  obtain ⟨b,hb,hx⟩ := square_contributor hk
  by_cases he : a = b
  · exact he.symm ▸ hx
  · exact (square_mark_apart.mp (h a ha b hb he) j k hj hx hm).elim

theorem square_parts_assemble (h : SquareSeparated S) :
    squareParts (squareAssemble S) = S := by
  ext a
  rw [square_parts_mem]
  constructor
  · rintro ⟨i,hi,he⟩
    rw [← square_mark_ne,square_assemble_mark h] at hi
    obtain ⟨b,hb,hx⟩ := square_contributor hi
    have e : b = a := Subtype.ext ((square_member_piece h hb hx).symm.trans he)
    exact e ▸ hb
  · intro ha
    obtain ⟨i,hi⟩ := a.property
    have hx := square_mark_ne.mpr hi.1
    refine ⟨i,?_,square_member_piece h ha hx⟩
    rwa [← square_mark_ne,square_assemble_mark h,square_sum_at h ha hx]

def squareEquiv (N L : ℕ) [NeZero L] : SquareFamily N L ≃ Profile N 2 L where
  toFun s := squareAssemble s.val
  invFun x := ⟨squareParts x,square_parts_separated x⟩
  left_inv s := Subtype.ext (square_parts_assemble s.property)
  right_inv := square_assemble_parts

end
end PolymerGas.Point
