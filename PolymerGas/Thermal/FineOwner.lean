import PolymerGas.Thermal.SheetOwner

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section

variable {b B a : ℕ} [NeZero b] [NeZero B] [NeZero a]

theorem fine_owner (h : B = 2*b) (π : ZMod B →+* ZMod b)
    (ρ : ZMod (B*a) →+* ZMod (b*a)) (d : Bool) (i : ZMod (b*a))
    (x : ZMod B)
    (hx : π x = (equalBlocks b a).owner (slabIndex d i)) :
    ∃! j, ρ j = i ∧ (equalBlocks B a).owner (slabIndex d j) = x := by
  let k := slabIndex d i
  obtain ⟨c, hc, hcu⟩ := two_sheets π h x
  have hc' : sheet B c ((equalBlocks b a).owner k) = x := by
    simpa [k, hx] using hc
  let lift := sheet (B*a) c k
  have map_sheet : ρ lift = k := by
    exact sheet_projects ρ c k
  have own_lift : (equalBlocks B a).owner (sheet (B*a) c k) = x := by
    rw [sheet_owner h c k, hc']
  cases d with
  | false =>
      refine ⟨lift, ?_, ?_⟩
      · constructor
        · simpa [k] using map_sheet
        · simpa [lift, slabIndex] using own_lift
      · rintro j ⟨hj, hjx⟩
        obtain ⟨c', hcj, _⟩ := two_sheets ρ
          (show B*a = 2*(b*a) by rw [h,mul_assoc]) j
        have hbranch : sheet B c' ((equalBlocks b a).owner i) = x := by
          calc
            sheet B c' ((equalBlocks b a).owner i) =
                (equalBlocks B a).owner (sheet (B*a) c' i) := (sheet_owner h c' i).symm
            _ = (equalBlocks B a).owner j := by rw [← hcj, hj]
            _ = x := by simpa [slabIndex] using hjx
        have hcc : c' = c := hcu c' (by simpa [hx] using hbranch)
        subst c'
        rw [hj] at hcj
        simpa [lift, k] using hcj.symm
  | true =>
      refine ⟨lift - 1, ?_, ?_⟩
      · constructor
        · rw [map_sub, map_sheet]
          simp [k, slabIndex]
        · change (equalBlocks B a).owner (slabIndex true (lift - 1)) = x
          rw [show slabIndex true (lift - 1) = lift by simp [slabIndex]]
          simpa [lift] using own_lift
      · intro j hj
        rcases hj with ⟨hj, hjx⟩
        obtain ⟨c', hcj, _⟩ := two_sheets ρ
          (show B*a = 2*(b*a) by rw [h,mul_assoc]) (j+1)
        have hrho : ρ (j+1) = k := by
          rw [map_add, hj]
          simp [k, slabIndex]
        have hbranch : sheet B c' ((equalBlocks b a).owner k) = x := by
          calc
            sheet B c' ((equalBlocks b a).owner k) =
                (equalBlocks B a).owner (sheet (B*a) c' k) := (sheet_owner h c' k).symm
            _ = (equalBlocks B a).owner (j+1) := by rw [← hcj, hrho]
            _ = x := by simpa [slabIndex] using hjx
        have hcc : c' = c := hcu c' (by simpa [hx] using hbranch)
        subst c'
        have he : j+1 = lift := by simpa [lift, k, hrho] using hcj.symm
        calc
          j = (j+1)-1 := by simp
          _ = lift-1 := congrArg (fun z : ZMod (B*a) => z-1) he

end
end PolymerGas.Thermal
