import PolymerGas.Point.SquarePropagation

/-! In two dimensions neighboring face centers across an edge also make contact. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {r : TorusSite 2 L} {z : Profile N 2 L}

def faceNeighbors {L : ℕ} (i j : TorusSite 2 L) :=
  ∃ (c d : Tile 2 L) (b : Link 2 L),
    i = .inr (.inr c) ∧ j = .inr (.inr d) ∧ IsFace b.val c.val ∧ IsFace b.val d.val

def squareGraph (L : ℕ) : Contact (TorusSite 2 L) where
  meet i j := (spatialGraph 2 L).meet i j ∨ faceNeighbors i j
  self i := .inl ((spatialGraph 2 L).self i)
  symm := by
    rintro i j (h | ⟨c,d,b,rfl,rfl,hc,hd⟩)
    · exact .inl ((spatialGraph 2 L).symm h)
    · exact .inr ⟨d,c,b,rfl,rfl,hd,hc⟩

def SquareRoot (r : TorusSite 2 L) (z : Profile N 2 L) :=
  (squareGraph L).Rooted r (footprint z) ∧ Propagates z

def vertexSide {L : ℕ} : TorusSite 2 L → Bool
  | .inl _ => true
  | _ => false

def centerValue (z : Profile N 2 L) : TorusSite 2 L → ZMod N
  | .inl a => z.vertex a
  | .inr (.inr c) => z.tile c
  | _ => 0

omit [NeZero L] in
theorem square_separate (a : Vtx 2 L) (c : Tile 2 L) :
    ¬ (squareGraph L).meet (.inl a) (.inr (.inr c)) := by
  rintro (h | ⟨_,_,_,h,_⟩)
  · exact vertex_face a c h
  · cases h

theorem square_same_side (h : SquareRoot r z) (he : z.links = ∅)
    {i : TorusSite 2 L} (hi : i ∈ footprint z) : vertexSide i = vertexSide r := by
  have hh := h.1.2 i hi
  clear hi
  induction hh with
  | refl => rfl
  | @tail j k _ e ih =>
    obtain ⟨hj,hk,hm⟩ := e
    have hn (b : Link 2 L) : Sum.inr (Sum.inl b) ∉ footprint z := by
      rw [mem_footprint]
      change b ∉ z.links
      rw [he]
      exact Finset.notMem_empty _
    refine Eq.trans ?_ ih
    rcases j with a | b | c <;> rcases k with d | u | w
    · rfl
    · exact (hn u hk).elim
    · exact (square_separate a w hm).elim
    · exact (hn b hj).elim
    · exact (hn b hj).elim
    · exact (hn b hj).elim
    · exact (square_separate d c ((squareGraph L).symm hm)).elim
    · exact (hn u hk).elim
    · rfl

end
end PolymerGas.Point
