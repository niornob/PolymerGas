import PolymerGas.Thermal.LabelMatch

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {b B a r N D L : ℕ} [NeZero b] [NeZero B] [NeZero a] [NeZero L] [NeZero N]
    {p q : ℤ} {c : ZMod B} {C : TimeCover b B a}
    {M m : ℕ} [NeZero M] [NeZero m] {T : TimeBlocks M m}

local notation "topLabels" => Labels (equalBlocks B a) N D L p q
local notation "lowLabels" => Labels (equalBlocks b a) N D L p q

variable {z z' : Labels (equalBlocks B a) N D L p q} {w w' : Labels (equalBlocks b a) N D L p q} {s : ℕ} {u : ZMod B}

namespace LabelMatch

omit [NeZero N] in
theorem on_band (h : LabelMatch C r c z w) : ∀ i ∈ footprint z, Span r c i := by
  rcases z with z|z <;> rcases w with w|w <;> simp only [LabelMatch] at h
  all_goals first | contradiction | (rintro _ ⟨i,hi,rfl⟩; exact h.band i hi)

omit [NeZero N] in
theorem preimage (h : LabelMatch C r c z w) (j) (hj : j ∈ footprint w) :
    ∃ i ∈ footprint z, C.coarse i = j := by
  rcases z with z|z <;> rcases w with w|w <;> simp only [LabelMatch] at h
  all_goals first | contradiction | (
    obtain ⟨v,hv,rfl⟩ := hj
    obtain ⟨k,hk,rfl⟩ := h.onto _ hv
    exact ⟨_,⟨k,hk,rfl⟩,block_map C _ k⟩)

omit [NeZero N] in
theorem lower (h : LabelMatch C r c z w) (h' : LabelMatch C s u z w') :
    w = w' := by
  rcases z with z|z <;> rcases w with w|w <;> rcases w' with w'|w' <;>
    simp only [LabelMatch] at h h'
  all_goals first | contradiction | (congr 1; exact Subtype.ext (h.down_unique h'))

omit [NeZero N] in
theorem upper (h : LabelMatch C r c z w) (h' : LabelMatch C s u z' w)
    {t : ℕ} (hu : Span t c u) (hr : r+(t+s) < b) : z = z' := by
  rcases z with z|z <;> rcases z' with z'|z' <;> rcases w with w|w <;>
    simp only [LabelMatch] at h h'
  all_goals first | contradiction | (
    congr 1
    exact Subtype.ext (h.up_unique (h'.recenter (h'.band.widen hu)) hr))

omit [NeZero N] in
theorem size (h : LabelMatch C r c z w) (hr : 2*r < b) :
    Sum.elim siteSize siteSize z = Sum.elim siteSize siteSize w := by
  rcases z with z|z <;> rcases w with w|w <;> simp only [LabelMatch] at h
  all_goals first | contradiction | exact size_match (z := z) (w := w) h hr

end LabelMatch

end
end PolymerGas.Thermal
