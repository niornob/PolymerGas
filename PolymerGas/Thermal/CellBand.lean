import PolymerGas.Thermal.TimeCover
import PolymerGas.Thermal.FineOwner

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {b B a r : ℕ} [NeZero b] [NeZero B] [NeZero a] {R : Type} [CommRing R]
    {X : Cellular R} {p : ℤ} {d : Bool} {c : ZMod B} {C : TimeCover b B a}
    {z : Spacetime.Col X p (B*a)} {w : Spacetime.Col X p (b*a)}

theorem cell_fiber (C : TimeCover b B a) (d : Bool)
    (j : Spacetime.Cell X p (b*a)) (x : ZMod B)
    (hx : C.coarse x = timeBlock (equalBlocks b a) d j) :
    ∃! i, C.cellMap i = j ∧ timeBlock (equalBlocks B a) d i = x := by
  rcases j with ⟨j,v⟩ | ⟨j,v⟩
  · obtain ⟨k,⟨hk,hx'⟩,hu⟩ := fine_owner C.twice C.coarse C.fine false j x hx
    refine ⟨.inl (k,v),⟨by simp [TimeCover.cellMap,hk],hx'⟩,?_⟩
    rintro (⟨i,w⟩|⟨i,w⟩) ⟨hi,hi'⟩
    · simp only [TimeCover.cellMap,Sum.inl.injEq,Prod.mk.injEq] at hi
      rw [hu i ⟨hi.1,hi'⟩,hi.2]
    · cases hi
  · obtain ⟨k,⟨hk,hx'⟩,hu⟩ := fine_owner C.twice C.coarse C.fine d j x hx
    refine ⟨.inr (k,v),⟨by simp [TimeCover.cellMap,hk],hx'⟩,?_⟩
    rintro (⟨i,w⟩|⟨i,w⟩) ⟨hi,hi'⟩
    · cases hi
    · simp only [TimeCover.cellMap,Sum.inr.injEq,Prod.mk.injEq] at hi
      rw [hu i ⟨hi.1,hi'⟩,hi.2]

theorem cell_inj {i j : Spacetime.Cell X p (B*a)} {s : ℕ} (hr : r+s < b)
    (hi : Span r c (timeBlock (equalBlocks B a) d i))
    (hj : Span s c (timeBlock (equalBlocks B a) d j))
    (he : C.cellMap i = C.cellMap j) : i = j := by
  have h := project_inj C.coarse hr (hi.symm.trans hj) (by rw [block_map,block_map,he])
  exact (cell_fiber C d (C.cellMap j) _ (block_map C d j)).unique ⟨he,h⟩ ⟨rfl,rfl⟩

theorem cell_lift (C : TimeCover b B a) (hr : 2*r < b)
    {j : Spacetime.Cell X p (b*a)}
    (hj : Span r (C.coarse c) (timeBlock (equalBlocks b a) d j)) :
    ∃! i, C.cellMap i = j ∧ Span r c (timeBlock (equalBlocks B a) d i) := by
  obtain ⟨x,⟨hx,hx'⟩,_⟩ := lift_band C.coarse hr c _ hj
  obtain ⟨i,⟨hi,hi'⟩,_⟩ := cell_fiber C d j x hx'
  rw [← hi'] at hx
  exact ⟨i,⟨hi,hx⟩,fun k hk => cell_inj (by omega) hk.2 hx (hk.1.trans hi.symm)⟩

end
end PolymerGas.Thermal
