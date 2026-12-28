import PolymerGas.Activity.Split

/-! A family is recovered from the set of its fine chains. -/

namespace PolymerGas.Activity
open Cubical Spacetime Gas
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} {G : Grid X D L} {T : TimeBlocks M m} {d : Bool} {p : ℤ}

omit [NeZero N] [NeZero m] [NeZero L] in
theorem roster_injective : Function.Injective (roster (G := G) (T := T) (d := d) (p := p)) := by
  intro r s h
  exact Subtype.ext (Finset.image_injective Subtype.val_injective h)

omit [NeZero N] [NeZero m] [NeZero L] in
theorem roster_good (r : Full G T d p) : Good (Apart G T d p) (roster r) := by
  intro x hx y hy hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  exact r.property i hi j hj (fun h => hn (congrArg Subtype.val h))

theorem roster_split (r : Full G T d p) :
    ∃ S ⊆ large G T d p, ∃ s : Little G T d p, joined S s = roster r := by
  let S := (roster r) ∩ large G T d p
  let V := Finset.univ.filter fun i : Small G T d p => i.val ∈ roster r
  have hv : Good separated V := fun i hi j hj hn =>
    roster_good r i.val (Finset.mem_filter.mp hi).2 j.val (Finset.mem_filter.mp hj).2
      (fun he => hn (Subtype.ext he))
  refine ⟨S,Finset.inter_subset_right,⟨V,hv⟩,?_⟩
  ext x
  rw [joined,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (hx|⟨i,hi,rfl⟩)
    · exact (Finset.mem_inter.mp hx).1
    · exact (Finset.mem_filter.mp hi).2
  · intro hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    rcases lt_or_ge (8 * (roots G T d a.val).card) L with hs|hl
    · let i : Small G T d p := ⟨a.val,a.property.1,a.property.2.1,a.property.2.2,hs⟩
      exact .inr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
    · exact .inl (Finset.mem_inter.mpr ⟨hx,large_iff.mpr
        ⟨a.property.1,a.property.2.1,a.property.2.2,hl⟩⟩)

theorem joined_full {S : Finset (Spacetime.Col X (p+1) M)} (hS : S ⊆ large G T d p)
    (s : Little G T d p) (hg : Good (Apart G T d p) (joined S s)) :
    ∃ r : Full G T d p, roster r = joined S s := by
  let U := Finset.univ.filter fun i : G.BlockPolymer T d p => i.val ∈ joined S s
  have hu : Good (fun i j : G.BlockPolymer T d p => Apart G T d p i.val j.val) U :=
    fun i hi j hj hn => hg _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
      (fun he => hn (Subtype.ext he))
  refine ⟨⟨U,hu⟩,?_⟩
  ext x
  rw [roster,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2
  intro hx
  have ha : ∃ i : G.BlockPolymer T d p, i.val = x := by
    rcases Finset.mem_union.mp hx with hl|hs
    · obtain ⟨hc,hn,hk,_⟩ := large_iff.mp (hS hl)
      exact ⟨⟨x,hc,hn,hk⟩,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨⟨_,i.property.1,i.property.2.1,i.property.2.2.1⟩,rfl⟩
  obtain ⟨i,rfl⟩ := ha
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩

end
end PolymerGas.Activity
