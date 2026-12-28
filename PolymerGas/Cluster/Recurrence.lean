import PolymerGas.Cluster.Component

/-! The labelled recurrence before summing the polymer labels. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {V P : Type} [LinearOrder V] (ζ : P → P → ℂ) (u : V → P)
    {s a : Finset V} {x : V}

theorem component_sum (ha : a ⊆ s) (hx : x ∈ a) :
    (∑ g ∈ (edges s).powerset with component s x g = a, ∏ e ∈ g, edgeWeight ζ u e) =
      phi ζ u a * factor ζ u (s \ a) := by
  rw [phi, if_pos (show a.Nonempty from ⟨x,hx⟩), expand_graphs, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product (f := fun p : Finset (V × V) × Finset (V × V) =>
    (∏ e ∈ p.1, edgeWeight ζ u e) * ∏ e ∈ p.2, edgeWeight ζ u e)]
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2)
    (fun g => (g ∩ edges a, g \ edges a)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨g,h⟩ hp
    obtain ⟨hg,hh⟩ := Finset.mem_product.mp hp
    obtain ⟨hu,he⟩ := join_component ha hx hg (Finset.mem_powerset.mp hh)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,he⟩
  · intro g hg
    obtain ⟨hg,he⟩ := Finset.mem_filter.mp hg
    obtain ⟨hc,hs⟩ := component_split (Finset.mem_powerset.mp hg) he
    exact Finset.mem_product.mpr ⟨hc, Finset.mem_powerset.mpr hs⟩
  · rintro ⟨g,h⟩ hp
    obtain ⟨hg,hh⟩ := Finset.mem_product.mp hp
    have hg' := (mem_connected.mp hg).1
    have hd := Finset.disjoint_left.mp (disjoint_side (Finset.mem_powerset.mp hh))
    apply Prod.ext <;> ext e <;> simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    · exact ⟨fun ⟨h₁,h₂⟩ => h₁.resolve_right (hd h₂), fun he => ⟨Or.inl he,hg' he⟩⟩
    · exact ⟨fun ⟨h₁,h₂⟩ => h₁.resolve_left (mt (@hg' e) h₂),
        fun he => ⟨Or.inr he, fun hm => hd hm he⟩⟩
  · intro g _
    ext e
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · rintro ⟨g,h⟩ hp
    obtain ⟨hg,hh⟩ := Finset.mem_product.mp hp
    exact (Finset.prod_union ((disjoint_side (Finset.mem_powerset.mp hh)).mono_left
      (mem_connected.mp hg).1)).symm

theorem root_recurrence (hx : x ∈ s) :
    factor ζ u s = ∑ a ∈ s.powerset with x ∈ a, phi ζ u a * factor ζ u (s \ a) := by
  have maps : ∀ g ∈ (edges s).powerset,
      component s x g ∈ s.powerset.filter (fun a => x ∈ a) :=
    fun g _ => Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), component_mem hx g⟩
  rw [expand_graphs, ← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨hs,hx⟩ := Finset.mem_filter.mp ha
  exact component_sum ζ u (Finset.mem_powerset.mp hs) hx

end
end PolymerGas.Cluster
