import PolymerGas.Thermal.ChainMatch

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

variable {b B a r : ℕ} [NeZero b] [NeZero B] [NeZero a] {R : Type} [CommRing R]
    {X : Cellular R} {p : ℤ} {d : Bool} {c : ZMod B} {C : TimeCover b B a}
    {z : Spacetime.Col X p (B*a)} {w : Spacetime.Col X p (b*a)}
variable {D L : ℕ}

def TimeCover.siteMap (C : TimeCover b B a) : Site D L p B → Site D L p b
  | .inl (i,x) => .inl (C.coarse i,x)
  | .inr (i,x) => .inr (C.coarse i,x)

omit [NeZero B] [NeZero b] [NeZero a] in
theorem site_block (C : TimeCover b B a) (i : Site D L p B) :
    block (C.siteMap i) = C.coarse (block i) := by cases i <;> rfl

omit [NeZero B] [NeZero b] [NeZero a] in
theorem site_space (C : TimeCover b B a) (i : Site D L p B) :
    space (C.siteMap i) = space i := by cases i <;> rfl

theorem address_map (C : TimeCover b B a) (G : Grid X D L) (d : Bool)
    (i : Spacetime.Cell X p (B*a)) :
    G.address (equalBlocks b a) d (C.cellMap i) = C.siteMap (G.address (equalBlocks B a) d i) := by
  rcases i with ⟨i,x⟩|⟨i,x⟩
  · simp [TimeCover.cellMap,TimeCover.siteMap,Grid.address,project_owner C.twice C.coarse C.fine]
  · simp [TimeCover.cellMap,TimeCover.siteMap,Grid.address,
      project_aligned_owner C.twice C.coarse C.fine]

variable {i j : Site D L p B}

omit [NeZero B] [NeZero b] [NeZero a] in
theorem site_inj (hr : 2*r < b)
    (hi : Span r c (block i)) (hj : Span r c (block j)) (he : C.siteMap i = C.siteMap j) :
    i = j := by
  have ht := congrArg block he
  rw [site_block,site_block] at ht
  have heq := project_inj C.coarse (by omega : r+r < b) (hi.symm.trans hj) ht
  rcases i with ⟨v,x⟩|⟨v,x⟩ <;> rcases j with ⟨u,y⟩|⟨u,y⟩ <;>
    simp_all only [TimeCover.siteMap,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,block,
      reduceCtorEq]

omit [NeZero B] [NeZero b] [NeZero a] in
theorem site_covers (C : TimeCover b B a) (hr : 2*r < b)
    (hi : Span r c (block i)) (hj : Span r c (block j)) :
    Covers (C.siteMap i) (C.siteMap j) ↔ Covers i j := by
  rw [Covers,Covers,site_block,site_block,site_space,site_space]
  exact and_congr ⟨project_inj C.coarse (by omega) (hi.symm.trans hj),congrArg _⟩ Iff.rfl

omit [NeZero B] [NeZero b] [NeZero a] in
theorem site_meet (C : TimeCover b B a) (hr : 2*r+1 < b)
    (hi : Span r c (block i)) (hj : Span r c (block j)) :
    (blockContact D L p b).meet (C.siteMap i) (C.siteMap j) ↔ (blockContact D L p B).meet i j := by
  simp only [blockContact,site_block,site_space,nearby_iff C.coarse hr hi hj]

end
end PolymerGas.Thermal
