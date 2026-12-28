import PolymerGas.Activity.FamilyPhase

namespace PolymerGas.Activity
open scoped Classical

theorem powerset_disjSum {α β : Type} (S : Finset α) (T : Finset β)
    (f : Finset (α ⊕ β) → ℂ) :
    (∑ u ∈ (S.disjSum T).powerset, f u) =
      ∑ s ∈ S.powerset, ∑ t ∈ T.powerset, f (s.disjSum t) := by
  change (∑ u ∈ (S.disjSum T).powerset, f u) =
    ∑ s ∈ S.powerset, ∑ t ∈ T.powerset, (fun s t => f (s.disjSum t)) s t
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun u _ => (u.toLeft, u.toRight))
    (fun st _ => st.1.disjSum st.2) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    simpa using Finset.subset_disjSum.mp (Finset.mem_powerset.mp hu)
  · intro st hst
    rw [Finset.mem_powerset]
    apply Finset.disjSum_subset.mpr
    constructor
    · simpa using Finset.mem_powerset.mp (Finset.mem_product.mp hst).1
    · simpa using Finset.mem_powerset.mp (Finset.mem_product.mp hst).2
  · intro u hu
    exact Finset.toLeft_disjSum_toRight
  · intro st hst
    simp
  · intro u hu
    rw [Finset.toLeft_disjSum_toRight]

end PolymerGas.Activity
