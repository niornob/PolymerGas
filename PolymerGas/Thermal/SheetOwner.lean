import PolymerGas.Thermal.Sheets
import PolymerGas.Thermal.CircleLog

/-! Equal subdivisions commute with projection to the shorter circle.
The sheet can change at the seam, so project before comparing indices. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section

variable {b B a : ℕ} [NeZero b] [NeZero B] [NeZero a] (h : B = 2*b)

theorem equal_cut (j : ℕ) : (equalBlocks b a).cut j = j*a := by
  simp [equalBlocks,TimeBlocks.balanced,NeZero.pos b]

include h in
theorem sheet_owner (c : Bool) (x : ZMod (b*a)) :
    (equalBlocks B a).owner (sheet (B*a) c x) =
      sheet B c ((equalBlocks b a).owner x) := by
  have hm : B*a = 2*(b*a) := by rw [h,mul_assoc]
  obtain ⟨hl,hu⟩ := (equalBlocks b a).bounds x
  rw [equal_cut] at hl hu
  apply TimeBlocks.owner_eq
  · rw [equal_cut,sheet_value h,sheet_value hm,add_mul]
    cases c <;> simp [hl]
  · rw [equal_cut,sheet_value h,sheet_value hm]
    rw [add_right_comm,add_mul]
    cases c <;> simp [hu]

include h in
theorem project_owner (π : ZMod B →+* ZMod b) (ρ : ZMod (B*a) →+* ZMod (b*a))
    (i : ZMod (B*a)) :
    π ((equalBlocks B a).owner i) = (equalBlocks b a).owner (ρ i) := by
  obtain ⟨c,hc,_⟩ := two_sheets ρ (show B*a = 2*(b*a) by rw [h,mul_assoc]) i
  calc
    _ = π ((equalBlocks B a).owner (sheet (B*a) c (ρ i))) := by rw [hc]
    _ = _ := by rw [sheet_owner h,sheet_projects]

include h in
theorem project_aligned_owner (π : ZMod B →+* ZMod b) (ρ : ZMod (B*a) →+* ZMod (b*a))
    (d : Bool) (i : ZMod (B*a)) :
    π ((equalBlocks B a).owner (slabIndex d i)) = (equalBlocks b a).owner (slabIndex d (ρ i)) := by
  rw [project_owner h π ρ]
  cases d <;> simp [slabIndex]

end
end PolymerGas.Thermal
