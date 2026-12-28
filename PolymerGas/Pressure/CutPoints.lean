import PolymerGas.Pressure.CutAxis

/-! Full boxes, their interiors and the vertices left over by the tiling. -/

namespace PolymerGas.Pressure
open Cubical
open scoped Classical
noncomputable section

variable {d L l a : ℕ} [NeZero L]

abbrev BoxIndex (d L l : ℕ) := Fin d → Fin (L/l)
abbrev LocalIndex (d l a : ℕ) := Fin d → Fin (l-2*a)

def boxPoint (k : BoxIndex d L l) (i : LocalIndex d l a) : Vertex d L :=
  fun j => axisMap L l a (k j,i j)

omit [NeZero L] in
theorem box_unique {k k' : BoxIndex d L l} {i i' : LocalIndex d l a}
    (h : boxPoint k i = boxPoint k' i') : k = k' ∧ i = i' := by
  have he (j : Fin d) : (k j,i j) = (k' j,i' j) :=
    axis_injective L l a (congrFun h j)
  exact ⟨funext fun j => congrArg Prod.fst (he j),funext fun j => congrArg Prod.snd (he j)⟩

def boxPoints (d L l a : ℕ) [NeZero L] : Finset (Vertex d L) :=
  Finset.univ.image fun t : BoxIndex d L l × LocalIndex d l a => boxPoint t.1 t.2

theorem mem_boxPoints (x : Vertex d L) :
    x ∈ boxPoints d L l a ↔ ∃ k : BoxIndex d L l, ∃ i : LocalIndex d l a, boxPoint k i = x := by
  simp [boxPoints]

theorem card_boxPoints (d L l a : ℕ) [NeZero L] :
    (boxPoints d L l a).card = (L/l * (l-2*a))^d := by
  unfold boxPoints
  rw [Finset.card_image_of_injective]
  · simp [BoxIndex,LocalIndex,mul_pow]
  · intro u v h
    exact Prod.ext (box_unique h).1 (box_unique h).2

def cutCells (d L l a n : ℕ) [NeZero L] : Finset (Cell d L n) :=
  Finset.univ.filter fun c => c.val.1 ∉ boxPoints d L l a

theorem mem_cutCells {n : ℕ} (c : Cell d L n) :
    c ∈ cutCells d L l a n ↔ c.val.1 ∉ boxPoints d L l a := by
  simp [cutCells]

end
end PolymerGas.Pressure
