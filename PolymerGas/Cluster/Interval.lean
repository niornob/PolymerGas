import PolymerGas.Gas.Mixed

namespace PolymerGas.Cluster

open scoped BigOperators

theorem interval_sum {E : Type} [DecidableEq E] (w : E → ℂ) (t o : Finset E)
    (hd : Disjoint t o) :
    (∑ g ∈ (t ∪ o).powerset with t ⊆ g, ∏ e ∈ g, w e) =
      (∏ e ∈ t, w e) * ∏ e ∈ o, (1 + w e) := by
  classical
  rw [Finset.prod_one_add, Finset.mul_sum]
  apply Finset.sum_bij (fun g hg => g \ t)
  · intro g hg
    have hsub : g ⊆ t ∪ o := Finset.mem_powerset.mp (Finset.mem_filter.mp hg).1
    apply Finset.mem_powerset.mpr
    intro x hx
    rcases Finset.mem_union.mp (hsub (Finset.mem_sdiff.mp hx).1) with hxt | hxo
    · exact False.elim ((Finset.mem_sdiff.mp hx).2 hxt)
    · exact hxo
  · intro g₁ h₁ g₂ h₂ he
    have ht₁ := (Finset.mem_filter.mp h₁).2
    have ht₂ := (Finset.mem_filter.mp h₂).2
    ext x
    by_cases hx : x ∈ t
    · simp [ht₁ hx, ht₂ hx]
    · have h1 : x ∈ g₁ ↔ x ∈ g₁ \ t := by simp [Finset.mem_sdiff, hx]
      have h2 : x ∈ g₂ ↔ x ∈ g₂ \ t := by simp [Finset.mem_sdiff, hx]
      rw [h1, h2]
      exact Iff.of_eq (congrArg (fun s : Finset E => x ∈ s) he)
  · intro s hs
    refine ⟨t ∪ s, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro x hx
        rcases Finset.mem_union.mp hx with hxt | hxs
        · exact Finset.mem_union_left _ hxt
        · exact Finset.mem_union_right _ ((Finset.mem_powerset.mp hs) hxs)
      · exact Finset.subset_union_left
    · have hdis : Disjoint t s := hd.mono_right (Finset.mem_powerset.mp hs)
      ext x
      constructor
      · intro hx
        have hx' := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp hx'.1 with hxt | hxs
        · exact False.elim (hx'.2 hxt)
        · exact hxs
      · intro hxs
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_union_right _ hxs, ?_⟩
        exact fun hxt => Finset.disjoint_left.mp hdis hxt hxs
  · intro g hg
    have ht : t ⊆ g := (Finset.mem_filter.mp hg).2
    have hgu : g = t ∪ (g \ t) := by
      ext x
      by_cases hx : x ∈ t
      · simp [hx, ht hx]
      · simp [hx]
    have hdis : Disjoint t (g \ t) := Finset.disjoint_left.mpr (by
      intro x hxt hxd
      exact (Finset.mem_sdiff.mp hxd).2 hxt)
    rw [hgu, Finset.prod_union hdis]
    have hdiff : (t ∪ (g \ t)) \ t = g \ t := by
      ext x
      by_cases hxt : x ∈ t
      · simp [hxt]
      · simp [hxt]
    rw [hdiff]

end PolymerGas.Cluster
