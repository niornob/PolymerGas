import PolymerGas.Thermal.CyclicSpacing

namespace PolymerGas.Thermal
open Cubical Activity
open scoped Classical
noncomputable section

variable {D L r s : ℕ} [NeZero L] {p : ℤ}

/-- Closed neighborhoods in the periodic supremum metric on cell bases.
Cells with the same base can have different directions. -/
def tube (r : ℕ) (S : Finset (Cell D L p)) :=
  Finset.univ.filter fun b : Cell D L p =>
    ∃ a ∈ S, ∀ j, Span r (a.val.1 j) (b.val.1 j)

theorem mem_tube {S : Finset (Cell D L p)} {b : Cell D L p} :
    b ∈ tube r S ↔ ∃ a ∈ S, ∀ j, Span r (a.val.1 j) (b.val.1 j) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ b))

theorem tube_contains (S : Finset (Cell D L p)) (r : ℕ) : S ⊆ tube r S :=
  fun a ha => mem_tube.mpr ⟨a,ha,fun _ => Span.refl _ _⟩

theorem tube_add (S : Finset (Cell D L p)) (r s : ℕ) :
    tube s (tube r S) ⊆ tube (r+s) S := by
  intro b hb
  obtain ⟨c,hc,he⟩ := mem_tube.mp hb
  obtain ⟨a,ha,hf⟩ := mem_tube.mp hc
  exact mem_tube.mpr ⟨a,ha,fun j => (hf j).trans (he j)⟩

theorem tube_separated {A B : Finset (Cell D L p)} {x y : ZMod L} (j : Fin D)
    (ha : ∀ a ∈ A, a.val.1 j = x) (hb : ∀ b ∈ B, b.val.1 j = y)
    (hxy : ¬ Span (r+s+(r+s)) x y) :
    Disjoint (tube s (tube r A)) (tube s (tube r B)) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨a,ha',h₁⟩ := mem_tube.mp (tube_add A r s hu)
  obtain ⟨b,hb',h₂⟩ := mem_tube.mp (tube_add B r s hv)
  apply hxy
  rw [← ha a ha',← hb b hb']
  exact (h₁ j).trans (h₂ j).symm

end
end PolymerGas.Thermal
