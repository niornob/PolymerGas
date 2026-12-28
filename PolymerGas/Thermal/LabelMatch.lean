import PolymerGas.Thermal.SmallMatch
import PolymerGas.Thermal.TupleBand

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {b B a r N D L : ℕ} [NeZero b] [NeZero B] [NeZero a] [NeZero L] [NeZero N]
    {p q : ℤ} {c : ZMod B} {C : TimeCover b B a}
    {M m : ℕ} [NeZero M] [NeZero m] {T : TimeBlocks M m}

local notation "topLabels" => Labels (equalBlocks B a) N D L p q
local notation "lowLabels" => Labels (equalBlocks b a) N D L p q

def occupiedBlocks {X : Cellular (ZMod N)} {s : ℤ} (T : TimeBlocks M m) (d : Bool)
    (z : Spacetime.Col X s M) : Set (ZMod m) :=
  {v | ∃ i, z i ≠ 0 ∧ timeBlock T d i = v}

def footprint : Labels T N D L p q → Set (ZMod m) :=
  Sum.elim (fun x => occupiedBlocks T false x.val) (fun y => occupiedBlocks T true y.val)

omit [NeZero N] in
theorem footprint_nonempty (z : Labels T N D L p q) : (footprint z).Nonempty := by
  rcases z with z|z <;> obtain ⟨i,hi⟩ := Function.ne_iff.mp z.property.2.1 <;>
    exact ⟨_,i,hi,rfl⟩

theorem footprint_subset (hp : 1 < p+1+1) (hq : 1 < q+1+1) (z : Labels T N D L p q) :
    footprint z ⊆ labelBand hp hq z := by
  rcases z with z|z <;> rintro _ ⟨i,hi,rfl⟩ <;>
    exact Or.inl ⟨i,hi,(time_address _ _ _ _).symm⟩

def LabelMatch (C : TimeCover b B a) (r : ℕ) (c : ZMod B) : topLabels → lowLabels → Prop
  | .inl z,.inl w => ChainMatch C false r c z.val w.val
  | .inr z,.inr w => ChainMatch C true r c z.val w.val
  | _,_ => False

omit [NeZero N] in
theorem lift_label (C : TimeCover b B a) (hr : 2*(r+1) < b) (w : lowLabels)
    (hw : ∀ i ∈ footprint w, Span r (C.coarse c) i) :
    ∃ z : topLabels, LabelMatch C r c z w := by
  rcases w with w|w
  · obtain ⟨z,hz⟩ := small_lift C (c := c) (d := false) hr w (fun i hi => hw _ ⟨i,hi,rfl⟩)
    exact ⟨.inl z,hz⟩
  · obtain ⟨z,hz⟩ := small_lift C (c := c) (d := true) hr w (fun i hi => hw _ ⟨i,hi,rfl⟩)
    exact ⟨.inr z,hz⟩

omit [NeZero N] in
theorem project_label (C : TimeCover b B a) (hr : 2*(r+1) < b) (z : topLabels)
    (hz : ∀ i ∈ footprint z, Span r c i) :
    ∃ w : lowLabels, LabelMatch C r c z w := by
  rcases z with z|z
  · obtain ⟨w,hw⟩ := small_project C (c := c) (d := false) hr z (fun i hi => hz _ ⟨i,hi,rfl⟩)
    exact ⟨.inl w,hw⟩
  · obtain ⟨w,hw⟩ := small_project C (c := c) (d := true) hr z (fun i hi => hz _ ⟨i,hi,rfl⟩)
    exact ⟨.inr w,hw⟩

end
end PolymerGas.Thermal
