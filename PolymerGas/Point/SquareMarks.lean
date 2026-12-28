import PolymerGas.Point.SquareLabels

/-! A local mark stores a center value or an active-edge bit. This encoding also works over ZMod 1. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y : Profile N 2 L} {i j : TorusSite 2 L}

abbrev SquareField (N L : ℕ) := TorusSite 2 L → ZMod N × ℕ

def squareMark (x : Profile N 2 L) : SquareField N L
  | .inl a => (x.vertex a,0)
  | .inr (.inl b) => if b ∈ x.links then (0,1) else 0
  | .inr (.inr c) => (x.tile c,0)

def squareRead (u : SquareField N L) : Profile N 2 L :=
  ⟨fun a => (u (.inl a)).1, Finset.univ.filter fun b => u (.inr (.inl b)) ≠ 0,
    fun c => (u (.inr (.inr c))).1⟩

def squareEmpty (N L : ℕ) : Profile N 2 L := ⟨0,∅,0⟩

omit [NeZero L] in
theorem square_empty_mark : squareMark (squareEmpty N L) = 0 := by
  funext i
  rcases i with a | b | c <;> simp [squareMark,squareEmpty,Prod.mk_zero_zero]

theorem square_read_mark (x : Profile N 2 L) : squareRead (squareMark x) = x := by
  have he : (Finset.univ.filter fun b => squareMark x (.inr (.inl b)) ≠ 0) = x.links := by
    ext b
    by_cases h : b ∈ x.links <;> simp [squareMark,h,Prod.ext_iff]
  unfold squareRead
  rw [he]
  rfl

theorem square_mark_injective : Function.Injective (squareMark (N := N) (L := L)) :=
  Function.LeftInverse.injective square_read_mark

theorem square_mark_ne : squareMark x i ≠ 0 ↔ i ∈ footprint x := by
  rw [mem_footprint]
  rcases i with a | b | c
  · simp [squareMark,live,Prod.ext_iff]
  · by_cases h : b ∈ x.links <;> simp [squareMark,live,h,Prod.ext_iff]
  · simp [squareMark,live,Prod.ext_iff]

theorem square_read_local {u v : SquareField N L} (h : u i = v i) :
    squareMark (squareRead u) i = squareMark (squareRead v) i := by
  rcases i with a | b | c <;> simp [squareRead,squareMark,h]

theorem square_read_exact (u : SquareField N L)
    (h : ∀ i, ∃ x : Profile N 2 L, u i = squareMark x i) :
    squareMark (squareRead u) = u := by
  funext i
  obtain ⟨x,hx⟩ := h i
  rw [square_read_local hx,square_read_mark,hx]

theorem square_mark_apart : SquareApart x y ↔
    (squareGraph L).Apart (squareMark x) (squareMark y) := by
  simp only [SquareApart,Contact.Apart,square_mark_ne]
  exact ⟨fun h a b ha hb => h a ha b hb,fun h a ha b hb => h a b ha hb⟩

end
end PolymerGas.Point
