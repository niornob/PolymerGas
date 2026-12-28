import PolymerGas.Point.SquareFamilies
import PolymerGas.Point.SquareMarks

/-! Each occupied site selects its full contact component. The finset removes duplicate choices of a root. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y : Profile N 2 L} {i j : TorusSite 2 L}

def squarePiece (x : Profile N 2 L) (i : TorusSite 2 L) :=
  squareRead ((squareGraph L).piece (squareMark x) i)

theorem square_piece_mark (x : Profile N 2 L) (i : TorusSite 2 L) :
    squareMark (squarePiece x i) = (squareGraph L).piece (squareMark x) i := by
  refine square_read_exact _ fun j => ?_
  unfold Contact.piece
  split
  · exact ⟨x,rfl⟩
  · exact ⟨squareEmpty N L,by rw [square_empty_mark]; rfl⟩

theorem square_reach (x : Profile N 2 L) (i j : TorusSite 2 L) :
    (squareGraph L).Reach (squareMark x) i j ↔
      Relation.ReflTransGen (fun a b => a ∈ footprint x ∧ b ∈ footprint x ∧
        (squareGraph L).meet a b) i j := by
  have he : (squareGraph L).step (squareMark x) =
      fun a b => a ∈ footprint x ∧ b ∈ footprint x ∧ (squareGraph L).meet a b := by
    funext a b
    simp only [Contact.step,square_mark_ne]
  rw [Contact.Reach,he]

theorem square_connected (a : SquareLabel N L) :
    (squareGraph L).Connected (squareMark a.val) := by
  intro i j hi hj
  exact (square_reach _ _ _).mpr
    ((square_reroot a (square_mark_ne.mp hi)).2 j (square_mark_ne.mp hj))

theorem square_piece_root (hi : i ∈ footprint x) : SquareAt i (squarePiece x i) := by
  have hh : squareMark (squarePiece x i) i ≠ 0 := by
    rw [square_piece_mark,Contact.piece_self]
    exact square_mark_ne.mpr hi
  refine ⟨square_mark_ne.mp hh,fun j hj => (square_reach _ _ _).mp ?_⟩
  have hc : (squareGraph L).Connected (squareMark (squarePiece x i)) := by
    rw [square_piece_mark]
    exact Contact.piece_connected _ _ _
  exact hc i j hh (square_mark_ne.mpr hj)

def squareParts (x : Profile N 2 L) : Finset (SquareLabel N L) :=
  (footprint x).attach.image fun i => ⟨squarePiece x i.val, i.val,square_piece_root i.property⟩

theorem square_parts_mem (a : SquareLabel N L) :
    a ∈ squareParts x ↔ ∃ i ∈ footprint x, squarePiece x i = a.val := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i.val,i.property,rfl⟩
  · rintro ⟨i,hi,he⟩
    exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_attach _ _,Subtype.ext he⟩

theorem square_parts_separated (x : Profile N 2 L) : SquareSeparated (squareParts x) := by
  intro a ha b hb hn
  obtain ⟨i,_,hi⟩ := (square_parts_mem a).mp ha
  obtain ⟨j,_,hj⟩ := (square_parts_mem b).mp hb
  rw [square_mark_apart,← hi,← hj,square_piece_mark,square_piece_mark]
  apply Contact.pieces_apart
  intro he
  apply hn
  apply Subtype.ext
  apply square_mark_injective
  rwa [← hi,← hj,square_piece_mark,square_piece_mark]

end
end PolymerGas.Point
