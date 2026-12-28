import PolymerGas.Point.RootTotal
import PolymerGas.Point.LatticeDistance
import PolymerGas.Activity.Span

/-! Coding a nearby spatial site by its directions on the period-one torus and a signed displacement in every coordinate. -/

namespace PolymerGas.Point
open Gas Cubical Activity
open scoped Classical
noncomputable section

variable {D L n : ℕ} [NeZero L]

def shapeSite : TorusSite D L → TorusSite D 1
  | .inl a => .inl ⟨(0,a.val.2),a.property⟩
  | .inr (.inl b) => .inr (.inl ⟨(0,b.val.2),b.property⟩)
  | .inr (.inr c) => .inr (.inr ⟨(0,c.val.2),c.property⟩)

omit [NeZero L] in
theorem shape_ext {i j : TorusSite D L} (h : shapeSite i = shapeSite j)
    (he : (siteCube i).1 = (siteCube j).1) : i = j := by
  rcases i with a | b | c <;> rcases j with u | v | w <;>
    simp only [shapeSite,Sum.inl.injEq,Sum.inr.injEq,Subtype.mk.injEq,Prod.mk.injEq,true_and] at h <;> try contradiction
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext he h))
  · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext (Prod.ext he h)))
  · exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext (Prod.ext he h)))

def InReach (n : ℕ) (i j : TorusSite D L) : Prop :=
  ∀ r, Span (8*(1+n)) ((siteCube i).1 r) ((siteCube j).1 r)

def nearSites (n : ℕ) (i : TorusSite D L) := Finset.univ.filter (InReach n i)

omit [NeZero L] in
theorem span_digit {x y : ZMod L} (h : Span (8*(1+n)) x y) :
    ∃ a : Fin (17*(1+n)), y = x + (((a.val : ℤ) - (8*(1+n) : ℕ)) : ℤ) := by
  obtain ⟨k,hl,hu,he⟩ := h
  let a : Fin (17*(1+n)) := ⟨(k + (8*(1+n) : ℕ)).toNat, by omega⟩
  have ha : (a.val : ℤ) - (8*(1+n) : ℕ) = k := by unfold a; simp only; omega
  exact ⟨a,by rw [ha,he]⟩

end
end PolymerGas.Point
