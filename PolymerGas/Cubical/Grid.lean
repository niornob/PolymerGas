import PolymerGas.Cubical.DualBox

/-! Common spatial hypotheses for the primal and physically graded dual grids. -/
namespace PolymerGas.Cubical
noncomputable section

variable {R : Type} [CommRing R] {X : Cellular R} {d L : ℕ}

structure Grid (X : Cellular R) (d L : ℕ) where
  coord : ∀ q, X.cell q → Cell d L q
  faces : ∀ p a b, X.bd p a b ≠ 0 → IsFace (coord p a).val (coord (p+1) b).val
  exactOn : ∀ B : Box d L, PositiveExact X (fun q c => Inside B (coord q c).val)

def primalGrid (R : Type) [CommRing R] (d L : ℕ) [NeZero L] : Grid (torus R d L) d L where
  coord _ c := c
  faces _ _ _ h := entry_face (R := R) h
  exactOn B := box_positive R B

def orientedGrid (R : Type) [CommRing R] (d L : ℕ) [NeZero L] : Grid (dualGrid R d L) d L where
  coord q := (gridCell R d L q).symm
  faces := by
    intro p a b h
    obtain ⟨i,rfl⟩ := (gridCell R d L p).surjective a
    obtain ⟨j,rfl⟩ := (gridCell R d L (p+1)).surjective b
    rw [grid_entry] at h
    change IsFace i.val j.val
    apply entry_face (R := R)
    intro he
    exact h (by rw [dualEntry, he, mul_zero])
  exactOn B := dual_positive R B

namespace Grid
variable (G : Grid X d L)

def region (B : Box d L) (q : ℤ) (c : X.cell q) : Prop := Inside B (G.coord q c).val

def touch (q : ℤ) : Gas.Contact (X.cell q) :=
  Gas.Contact.ofClosures (fun c => {a | IsFace a (G.coord q c).val})
    (fun c => ⟨(G.coord q c).val, IsFace.refl _⟩)

theorem rows (p : ℤ) : (G.touch (p+1)).LocalRows (X.bd p) :=
  fun a b c hb hc => ⟨(G.coord p a).val, G.faces p a b hb, G.faces p a c hc⟩

end Grid
end
end PolymerGas.Cubical
