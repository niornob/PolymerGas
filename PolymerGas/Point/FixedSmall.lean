import PolymerGas.Point.InsertPartition
import PolymerGas.Point.RosterSplit
import PolymerGas.Point.FamilyValue

/-! Fixing a set of large fields changes each small activity by a product of point-charge pair factors. -/

namespace PolymerGas.Point
open Gas Cluster Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {A : Finset (TorusField N D L)}

def outerMultiplier (A : Finset (TorusField N D L)) (x : SmallLabel N D L) :=
  ∏ a ∈ A, pairFactor a x.val

theorem combined_pairs (hA : A ⊆ bigRoster N D L) (s : Finset (SmallLabel N D L))
    (x : SmallLabel N D L) :
    (∏ a ∈ combined A s, pairFactor a x.val) =
      outerMultiplier A x * ∏ y ∈ s, (1 + pointKernel y x) := by
  rw [combined,Finset.prod_union (big_disjoint hA s),Finset.prod_image Subtype.val_injective.injOn]
  simp only [outerMultiplier,pointKernel,add_sub_cancel]

theorem fresh_small (hA : A ⊆ bigRoster N D L) {s : Finset (SmallLabel N D L)}
    {x : SmallLabel N D L} (hx : x ∉ s) : x.val ∉ combined A s := by
  intro h
  rcases Finset.mem_union.mp h with ha | hs
  · exact x.property.2 (mem_big.mp (hA ha)).2
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hs
  exact hx (Subtype.ext he ▸ hy)

omit [NeZero N] in
theorem combined_insert (A : Finset (TorusField N D L)) (s : Finset (SmallLabel N D L))
    (x : SmallLabel N D L) : combined A (insert x s) = insert x.val (combined A s) := by
  rw [combined,combined,Finset.image_insert,Finset.union_insert]

theorem fixed_small_sum (hd : 3 ≤ D) (hl : 16 ≤ L) (hA : A ⊆ bigRoster N D L)
    (z : TorusField N D L → ℂ) :
    (∑ s : Finset (SmallLabel N D L), familyValue z (combined A s)) =
      familyValue z A * partition pointKernel
        (change (fun x : SmallLabel N D L => z x.val * phase x.val) (outerMultiplier A)) := by
  have he : combined A ∅ = A := by simp [combined]
  refine Eq.trans (insert_partition pointKernel (change (fun x : SmallLabel N D L => z x.val * phase x.val) (outerMultiplier A)) (fun s => familyValue z (combined A s))
    kernel_diagonal ?_) ?_
  · intro s x hx
    dsimp only
    rw [combined_insert,family_insert z (combined_subset hA s) (fresh_small hA hx)
      (mem_roster.mpr x.property.1) (label_filled hd hl x),combined_pairs hA,change]
    ring
  · dsimp only
    rw [he]

end
end PolymerGas.Point
