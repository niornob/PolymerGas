import PolymerGas.Activity.Degree
import PolymerGas.Cubical.Box

/-! Signed lifts of cyclic displacements. The bound never needs an
injectivity assumption on the reduction of an interval modulo its period. -/

namespace PolymerGas.Activity
open Cubical
noncomputable section

def Span {L : ℕ} (r : ℕ) (x y : ZMod L) : Prop :=
  ∃ k : ℤ, -(r : ℤ) ≤ k ∧ k ≤ r ∧ y = x + (k : ZMod L)

variable {L r s D m : ℕ} {x y z : ZMod L}

theorem Span.refl (x : ZMod L) (r : ℕ) : Span r x x := ⟨0,by simp⟩

theorem Span.symm (h : Span r x y) : Span r y x := by
  obtain ⟨k,hl,hh,rfl⟩ := h
  exact ⟨-k,by omega,by omega, by simp⟩

theorem Span.mono (h : Span r x y) (hrs : r ≤ s) : Span s x y := by
  obtain ⟨k,hl,hh,he⟩ := h
  exact ⟨k,by omega,by omega,he⟩

theorem Span.trans (h : Span r x y) (g : Span s y z) : Span (r+s) x z := by
  obtain ⟨k,hl,hh,rfl⟩ := h
  obtain ⟨j,hj,hj',rfl⟩ := g
  exact ⟨k+j,by omega,by omega,by simp [add_assoc]⟩

theorem span_near (h : Nearby x y) : Span 1 x y := by
  rcases h with rfl|rfl|rfl
  · exact .refl _ _
  · exact ⟨1,by simp⟩
  · exact ⟨-1,by simp [sub_eq_add_neg]⟩

theorem span_offsets {a : ZMod L} {i j : ℤ} (hx : x = a+i) (hy : y = a+j)
    (hl : i ≤ j + r) (hu : j ≤ i + r) : Span r x y :=
  ⟨j-i,by omega,by omega,by rw [hx,hy,Int.cast_sub]; abel⟩

theorem span_box [NeZero L] {B : Box D L} {a b : Cube D L}
    (ha : Inside B a) (hb : Inside B b) (j : Fin D) :
    Span (B j).width (a.1 j) (b.1 j) := by
  have aux {c : Cube D L} (h : Inside B c) :
      ∃ i : ℤ, 0 ≤ i ∧ i ≤ (B j).width ∧ c.1 j = (B j).start + i := by
    have hh := h j
    have hv : (c.1 j - (B j).start).val ≤ (B j).width := by
      split at hh
      · exact Nat.le_of_lt hh
      · exact hh
    exact ⟨(c.1 j - (B j).start).val,by omega,by omega,by simp⟩
  obtain ⟨i,hi,hu,he⟩ := aux ha
  obtain ⟨k,hk,hv,hf⟩ := aux hb
  exact span_offsets he hf (by omega) (by omega)

def Close {p q : ℤ} (r : ℕ) (a : Site D L p m) (b : Site D L q m) : Prop :=
  Span r (block a) (block b) ∧ ∀ j, Span r ((space a).1 j) ((space b).1 j)

variable {p q u : ℤ} {a : Site D L p m} {b : Site D L q m} {c : Site D L u m}

theorem Close.symm (h : Close r a b) : Close r b a :=
  ⟨h.1.symm,fun j => (h.2 j).symm⟩

theorem Close.mono (h : Close r a b) (hrs : r ≤ s) : Close s a b :=
  ⟨h.1.mono hrs,fun j => (h.2 j).mono hrs⟩

theorem Close.trans (h : Close r a b) (g : Close s b c) : Close (r+s) a c :=
  ⟨h.1.trans g.1,fun j => (h.2 j).trans (g.2 j)⟩

theorem contact_close {b : Site D L p m} (h : (blockContact D L p m).meet a b) :
    Close 1 a b := by
  obtain ⟨ht,y,ha,hb⟩ := h
  exact ⟨span_near ht,fun j => span_near (face_step ha hb j)⟩

theorem cover_close {b : Site D L p m} (h : Covers a b) : Close 1 a b :=
  contact_close ⟨.inl h.1.symm,_,IsFace.refl _,h.2⟩

end
end PolymerGas.Activity
