import PolymerGas.Cluster.Forest

/-! Exact interval of graphs giving a prescribed spanning tree. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {V : Type} [LinearOrder V]

def trees (s : Finset V) := (connected s).filter Forest

theorem mem_trees {s : Finset V} {t : Finset (V × V)} :
    t ∈ trees s ↔ t ⊆ edges s ∧ Spans s t ∧ Forest t := by
  simp [trees, mem_connected, and_assoc]

variable (k : V × V → ℕ) {s : Finset V} {t g : Finset (V × V)}

def optional (s : Finset V) (t : Finset (V × V)) :=
  (edges s \ t).filter fun e => Linked (before k t (k e)) e.1 e.2

theorem optional_disjoint (s : Finset V) (t : Finset (V × V)) :
    Disjoint t (optional k s t) := by
  exact Finset.disjoint_left.mpr fun _ ht ho =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp ho).1).2 ht

theorem keep_tree (hk : Function.Injective k) (hg : g ∈ connected s) :
    keep k g ∈ trees s := by
  obtain ⟨hsub,hsp⟩ := mem_connected.mp hg
  exact mem_trees.mpr ⟨(keep_sub k g).trans hsub, keep_spans k hsp, keep_forest k hk g⟩

private theorem kept_between (ht : Forest t) (hlo : t ⊆ g)
    (hhi : g ⊆ t ∪ optional k s t) : keep k g = t := by
  have hsub : keep k g ⊆ t := by
    intro e he
    obtain ⟨hmem,hsep⟩ := Finset.mem_filter.mp he
    rcases Finset.mem_union.mp (hhi hmem) with h | h
    · exact h
    · exact False.elim (hsep (link_mono (Finset.filter_subset_filter _ hlo)
        (Finset.mem_filter.mp h).2))
  refine Finset.Subset.antisymm hsub ?_
  intro e he
  have hke : e ∈ keep k t := by rwa [keep_eq k ht]
  refine Finset.mem_filter.mpr ⟨hlo he, fun h => (Finset.mem_filter.mp hke).2 ?_⟩
  exact link_mono (Finset.filter_subset_filter _ hsub) ((keep_link k).mpr h)

theorem keep_fiber (ht : t ∈ trees s) :
    (connected s).filter (fun g => keep k g = t) =
      (t ∪ optional k s t).powerset.filter (fun g => t ⊆ g) := by
  obtain ⟨hts, hsp, hf⟩ := mem_trees.mp ht
  ext g
  simp only [Finset.mem_filter, mem_connected, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hs,_⟩,rfl⟩
    refine ⟨?_,keep_sub k g⟩
    intro e he
    by_cases h : e ∈ keep k g
    · exact Finset.mem_union_left _ h
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hs he,h⟩, (keep_link k).mpr ?_⟩)
    exact of_not_not fun hn => h (Finset.mem_filter.mpr ⟨he, hn⟩)
  · rintro ⟨hhi,hlo⟩
    refine ⟨⟨?_, spans_mono hlo hsp⟩, kept_between k hf hlo hhi⟩
    intro e he
    rcases Finset.mem_union.mp (hhi he) with h | h
    · exact hts h
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1

end
end PolymerGas.Cluster
