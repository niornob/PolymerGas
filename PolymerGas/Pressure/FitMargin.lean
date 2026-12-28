import PolymerGas.Pressure.TileEquiv

/-! The local margin agrees with the global cut under the box relabeling. -/

namespace PolymerGas.Pressure
open Cubical
open scoped Classical
noncomputable section

variable {d L l a : ℕ} [NeZero L] [NeZero l]

omit [NeZero L] in
theorem fit_unique {k k' : BoxIndex d L l} {x y : Vertex d l}
    (h : fitVertex k x = fitVertex k' y) : k = k' ∧ x = y := by
  unfold fitVertex at h
  obtain ⟨hk,hi⟩ := box_unique h
  exact ⟨hk,funext fun j => ZMod.val_injective l (congrArg Fin.val (congrFun hi j))⟩

omit [NeZero L] in
theorem fit_val (k : BoxIndex d L l) (x : Vertex d l) (j : Fin d) :
    (fitVertex k x j).val = (k j).val*l + (x j).val := by
  unfold fitVertex boxPoint
  rw [axis_val,zero_add]

def firstBox (d l : ℕ) [NeZero l] : BoxIndex d l l :=
  fun _ => ⟨0,by rw [Nat.div_self (NeZero.pos l)]; decide⟩

omit [NeZero L] in
theorem first_unique (k : BoxIndex d l l) : k = firstBox d l := by
  funext j
  apply Fin.ext
  have hh := (k j).isLt
  change (k j).val = 0
  have := Nat.div_self (NeZero.pos l)
  omega

theorem fit_point (k : BoxIndex d L l) (i : LocalIndex d l a) :
    fitVertex k (boxPoint (firstBox d l) i) = boxPoint k i := by
  funext j
  apply ZMod.val_injective L
  rw [fit_val,boxPoint,boxPoint,axis_val,axis_val]
  simp [firstBox]

theorem fit_margin (k : BoxIndex d L l) (x : Vertex d l) :
    fitVertex k x ∈ boxPoints d L l a ↔ x ∈ boxPoints d l l a := by
  rw [mem_boxPoints,mem_boxPoints]
  constructor
  · rintro ⟨k',i,h⟩
    rw [← fit_point] at h
    exact ⟨firstBox d l,i,(fit_unique h).2⟩
  · rintro ⟨k',i,rfl⟩
    rw [first_unique k']
    exact ⟨k,i,(fit_point k i).symm⟩

omit [NeZero L] in
theorem margin_bounds {x : Vertex d l} (hx : x ∈ boxPoints d l l 1) (j : Fin d) :
    0 < (x j).val ∧ (x j).val + 1 < l := by
  obtain ⟨k,i,rfl⟩ := (mem_boxPoints x).mp hx
  rw [first_unique k,boxPoint,axis_val]
  simp only [firstBox,zero_mul,zero_add]
  have := (i j).isLt
  omega

end
end PolymerGas.Pressure
