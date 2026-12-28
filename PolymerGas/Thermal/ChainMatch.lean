import PolymerGas.Thermal.TimeCover

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {b B a r : ℕ} [NeZero b] [NeZero B] [NeZero a] {R : Type} [CommRing R]
    {X : Cellular R} {p : ℤ} {d : Bool} {c : ZMod B} {C : TimeCover b B a}
    {z : Spacetime.Col X p (B*a)} {w : Spacetime.Col X p (b*a)}

/-- Projection restricted to occupied fine cells. The radius constrains
only the upstairs chain. Surjectivity rules out extra labels below. -/
structure ChainMatch (C : TimeCover b B a) (d : Bool) (r : ℕ) (c : ZMod B)
    (z : Spacetime.Col X p (B*a)) (w : Spacetime.Col X p (b*a)) : Prop where
  band : InBand (equalBlocks B a) d r c z
  value : ∀ i, z i ≠ 0 → w (C.cellMap i) = z i
  onto : ∀ j, w j ≠ 0 → ∃ i, z i ≠ 0 ∧ C.cellMap i = j

namespace ChainMatch

omit [NeZero b] in
theorem occupied (h : ChainMatch C d r c z w) (i) (hi : z i ≠ 0) :
    w (C.cellMap i) ≠ 0 := by rwa [h.value i hi]

theorem below (h : ChainMatch C d r c z w) :
    InBand (equalBlocks b a) d r (C.coarse c) w := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := h.onto j hj
  rw [← block_map]
  exact project_span C.coarse (h.band i hi)

omit [NeZero b] in
theorem nonzero (h : ChainMatch C d r c z w) : z ≠ 0 ↔ w ≠ 0 := by
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨_,h.occupied i hi⟩
  · intro hw
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
    obtain ⟨i,hi,_⟩ := h.onto j hj
    exact Function.ne_iff.mpr ⟨i,hi⟩

omit [NeZero b] in
theorem down_unique {s : ℕ} {u : ZMod B} {w' : Spacetime.Col X p (b*a)}
    (h : ChainMatch C d r c z w) (h' : ChainMatch C d s u z w') : w = w' := by
  funext j
  by_cases he : ∃ i, z i ≠ 0 ∧ C.cellMap i = j
  · obtain ⟨i,hi,rfl⟩ := he
    rw [h.value i hi,h'.value i hi]
  exact (not_ne_iff.mp (mt (h.onto j) he)).trans (not_ne_iff.mp (mt (h'.onto j) he)).symm

omit [NeZero b] in
theorem recenter {s : ℕ} {u : ZMod B} (h : ChainMatch C d r c z w)
    (hu : InBand (equalBlocks B a) d s u z) : ChainMatch C d s u z w :=
  ⟨hu,h.value,h.onto⟩

end ChainMatch

end
end PolymerGas.Thermal
