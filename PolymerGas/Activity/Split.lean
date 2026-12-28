import PolymerGas.Activity.TestChain
import PolymerGas.Activity.PhysicalKP
import PolymerGas.Gas.Families

/-! Split a compatible family at the strict retained-size cutoff.
Large chains are indexed by their actual fine coordinates. -/

namespace PolymerGas.Activity
open Cubical Spacetime Gas
open scoped Classical
noncomputable section

variable {N M m D L : ℕ} [NeZero M] [NeZero m] [NeZero L] [NeZero N]
    {X : Cellular (ZMod N)} (G : Grid X D L) (T : TimeBlocks M m) (d : Bool) (p : ℤ)

abbrev Full := (G.fineContact T d (p+1)).Family ((product X M).bd p)
abbrev Little := {s : Finset (Small G T d p) // Good separated s}
abbrev Apart := (G.fineContact T d (p+1)).Apart (R := ZMod N)

def large := Finset.univ.filter fun x : Spacetime.Col X (p+1) M =>
  (product X M).boundary p x = 0 ∧ x ≠ 0 ∧ (G.fineContact T d (p+1)).Connected x ∧
  L ≤ 8 * (roots G T d x).card

variable {G T d p}

def roster (r : Full G T d p) := r.val.image Subtype.val
def joined (S : Finset (Spacetime.Col X (p+1) M)) (s : Little G T d p) :=
  S ∪ s.val.image Subtype.val
def Clear (S : Finset (Spacetime.Col X (p+1) M)) (s : Little G T d p) :=
  ∀ x ∈ S, ∀ i ∈ s.val, Apart G T d p x i.val

theorem large_iff {x : Spacetime.Col X (p+1) M} :
    x ∈ large G T d p ↔ (product X M).boundary p x = 0 ∧ x ≠ 0 ∧
      (G.fineContact T d (p+1)).Connected x ∧ L ≤ 8 * (roots G T d x).card := by
  simp [large]

theorem split_disjoint {S : Finset (Spacetime.Col X (p+1) M)} (hS : S ⊆ large G T d p)
    (s : Little G T d p) : Disjoint S (s.val.image Subtype.val) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact i.property.2.2.2.not_ge (large_iff.mp (hS hx)).2.2.2

theorem joined_unique {S V : Finset (Spacetime.Col X (p+1) M)}
    (hS : S ⊆ large G T d p) (hV : V ⊆ large G T d p) (s t : Little G T d p)
    (h : joined S s = joined V t) : S = V ∧ s = t := by
  have large_part {U} (hu : U ⊆ large G T d p) (u : Little G T d p) :
      joined U u ∩ large G T d p = U := by
    ext x
    simp only [joined,Finset.mem_inter,Finset.mem_union]
    exact ⟨fun ⟨hx,hl⟩ => hx.resolve_right (Finset.disjoint_left.mp
      (split_disjoint (Finset.Subset.refl _) u) hl),fun hx => ⟨.inl hx,hu hx⟩⟩
  have small_part {U} (hu : U ⊆ large G T d p) (u : Little G T d p) (i : Small G T d p) :
      i.val ∈ joined U u ↔ i ∈ u.val := by
    have hn : i.val ∉ U := fun hi => i.property.2.2.2.not_ge (large_iff.mp (hu hi)).2.2.2
    simp [joined,hn,Subtype.val_inj]
  refine ⟨by rw [← large_part hS s,h,large_part hV t],Subtype.ext ?_⟩
  ext i
  rw [← small_part hS s,← small_part hV t,h]

end
end PolymerGas.Activity
