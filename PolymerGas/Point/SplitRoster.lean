import PolymerGas.Point.SmallExpansion

/-! Separate the two ranges of sizes before summing over the compatible families. -/

namespace PolymerGas.Point
open Gas Cubical Matrix ZMod
open scoped Classical
noncomputable section

theorem split_roster {I : Type} [DecidableEq I] (A B : Finset I) (h : Disjoint A B)
    (w : Finset I → ℂ) :
    (∑ s ∈ (A ∪ B).powerset, w s) = ∑ t ∈ A.powerset, ∑ u ∈ B.powerset, w (t ∪ u) := by
  have he (s : Finset I) (hs : s ∈ (A ∪ B).powerset) : s ∩ A ∪ s ∩ B = s := by
    rw [← Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hs)]
  change (∑ s ∈ (A ∪ B).powerset, w s) =
    ∑ t ∈ A.powerset, ∑ u ∈ B.powerset, (fun t u => w (t ∪ u)) t u
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun s _ => (s ∩ A,s ∩ B)) (fun p _ => p.1 ∪ p.2) ?_ ?_ he ?_ ?_
  · intro s _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro p hp
    obtain ⟨ht,hu⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp ht) (Finset.mem_powerset.mp hu))
  · rintro ⟨t,u⟩ hp
    have ht : t ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
    have hu : u ⊆ B := Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
    have hd := Finset.disjoint_left.mp h
    apply Prod.ext <;> ext i <;> simp only [Finset.mem_inter,Finset.mem_union] <;> grind
  · intro s hs
    exact congrArg w (he s hs).symm

end
end PolymerGas.Point
