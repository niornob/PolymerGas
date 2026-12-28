import PolymerGas.Thermal.CellBand
import PolymerGas.Thermal.ChainMatch

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {b B a r : ℕ} [NeZero b] [NeZero B] [NeZero a] {R : Type} [CommRing R]
    {X : Cellular R} {p : ℤ} {d : Bool} {c : ZMod B} {C : TimeCover b B a}
    {z : Spacetime.Col X p (B*a)} {w : Spacetime.Col X p (b*a)}

namespace ChainMatch

theorem injective (h : ChainMatch C d r c z w) (hr : 2*r < b) :
    ∀ i j, z i ≠ 0 → z j ≠ 0 → C.cellMap i = C.cellMap j → i = j :=
  fun i j hi hj => cell_inj (by omega) (h.band i hi) (h.band j hj)

theorem agree (h : ChainMatch C d r c z w) {s : ℕ} (hr : s+r < b)
    {i} (hi : Span s c (timeBlock (equalBlocks B a) d i)) :
    w (C.cellMap i) = z i := by
  by_cases hn : w (C.cellMap i) ≠ 0
  · obtain ⟨j,hj,he⟩ := h.onto _ hn
    have e := cell_inj hr hi (h.band j hj) he.symm
    exact h.value i (e.symm ▸ hj)
  exact (not_ne_iff.mp hn).trans (not_ne_iff.mp (mt (h.occupied i) hn)).symm

theorem up_unique {s : ℕ} {z' : Spacetime.Col X p (B*a)}
    (h : ChainMatch C d r c z w) (h' : ChainMatch C d s c z' w) (hr : r+s < b) :
    z = z' := by
  funext i
  by_cases hi : z i ≠ 0
  · exact (h.value i hi).symm.trans (h'.agree hr (h.band i hi))
  by_cases hj : z' i ≠ 0
  · exact (h.agree (by omega) (h'.band i hj)).symm.trans (h'.value i hj)
  exact (not_ne_iff.mp hi).trans (not_ne_iff.mp hj).symm

theorem lift_exists (C : TimeCover b B a) (hr : 2*r < b)
    (hw : InBand (equalBlocks b a) d r (C.coarse c) w) :
    ∃ z, ChainMatch C d r c z w := by
  let z := fun i => if Span r c (timeBlock (equalBlocks B a) d i) then w (C.cellMap i) else 0
  have hz : InBand (equalBlocks B a) d r c z := by
    intro i hi
    by_contra hn
    exact hi (if_neg hn)
  refine ⟨z,hz,fun i hi => (if_pos (hz i hi)).symm,?_⟩
  intro j hj
  obtain ⟨i,⟨hi,hs⟩,_⟩ := cell_lift C hr (hw j hj)
  exact ⟨i,by simpa [z,hs,hi] using hj,hi⟩

theorem project_exists (C : TimeCover b B a) (hr : 2*r < b)
    (hz : InBand (equalBlocks B a) d r c z) : ∃ w, ChainMatch C d r c z w := by
  let f := fun j => ∃ i, z i ≠ 0 ∧ C.cellMap i = j
  let w := fun j => if h : f j then z h.choose else 0
  refine ⟨w,hz,?_,?_⟩
  · intro i hi
    have he : f (C.cellMap i) := ⟨i,hi,rfl⟩
    rw [show w (C.cellMap i) = z he.choose from dif_pos he]
    exact congrArg z (cell_inj (by omega) (hz _ he.choose_spec.1) (hz _ hi) he.choose_spec.2)
  · intro j hj
    by_contra hn
    exact hj (dif_neg (show ¬ f j from hn))

end ChainMatch

end
end PolymerGas.Thermal
