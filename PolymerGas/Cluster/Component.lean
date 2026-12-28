import PolymerGas.Cluster.Graph

/-! Splitting off the component of a specified position. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {V : Type} [LinearOrder V] {s a : Finset V} {x : V} {g h : Finset (V × V)}

def component (s : Finset V) (x : V) (g : Finset (V × V)) :=
  s.filter (Linked g x)

omit [LinearOrder V] in
theorem component_mem (hx : x ∈ s) (g : Finset (V × V)) : x ∈ component s x g :=
  Finset.mem_filter.mpr ⟨hx,fun _ _ => rfl⟩

private theorem component_closed (hg : g ⊆ edges s) {e : V × V} (he : e ∈ g) :
    e.1 ∈ component s x g ↔ e.2 ∈ component s x g := by
  obtain ⟨h₁,h₂,_⟩ := mem_edges.mp (hg he)
  simp only [component, Finset.mem_filter, h₁, h₂, true_and]
  exact ⟨fun h c hc => (h c hc).trans (hc e he),
    fun h c hc => (h c hc).trans (hc e he).symm⟩

theorem component_split (hg : g ⊆ edges s) (ha : component s x g = a) :
    g ∩ edges a ∈ connected a ∧ g \ edges a ⊆ edges (s \ a) := by
  subst a
  refine ⟨mem_connected.mpr ⟨Finset.inter_subset_right, ?_⟩, ?_⟩
  · intro y hy z hz c hc
    let d := fun v => if v ∈ component s x g then c v else false
    have hd : ∀ e ∈ g, d e.1 = d e.2 := by
      intro e he
      have h := component_closed (x := x) hg he
      by_cases h₁ : e.1 ∈ component s x g
      · have h₂ := h.mp h₁
        simpa [d, h₁, h₂] using hc e (Finset.mem_inter.mpr
          ⟨he,mem_edges.mpr ⟨h₁,h₂,(mem_edges.mp (hg he)).2.2⟩⟩)
      · simp [d, h₁, mt h.mpr h₁]
    have hxy := (Finset.mem_filter.mp hy).2 d hd
    have hxz := (Finset.mem_filter.mp hz).2 d hd
    simpa [d,hy,hz] using hxy.symm.trans hxz
  · intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨h₁,h₂,hlt⟩ := mem_edges.mp (hg he)
    have h := component_closed (x := x) hg he
    exact mem_edges.mpr ⟨Finset.mem_sdiff.mpr ⟨h₁, fun hi =>
      hn (mem_edges.mpr ⟨hi,h.mp hi,hlt⟩)⟩, Finset.mem_sdiff.mpr ⟨h₂, fun hi =>
      hn (mem_edges.mpr ⟨h.mpr hi,hi,hlt⟩)⟩, hlt⟩

theorem join_component (ha : a ⊆ s) (hx : x ∈ a) (hg : g ∈ connected a)
    (hh : h ⊆ edges (s \ a)) :
    g ∪ h ⊆ edges s ∧ component s x (g ∪ h) = a := by
  obtain ⟨hsub,hsp⟩ := mem_connected.mp hg
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨hi,hj,hlt⟩ := mem_edges.mp (hsub he)
      exact mem_edges.mpr ⟨ha hi,ha hj,hlt⟩
    · obtain ⟨hi,hj,hlt⟩ := mem_edges.mp (hh he)
      exact mem_edges.mpr ⟨(Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hj).1,hlt⟩
  · ext y
    constructor
    · intro hy
      have hl := (Finset.mem_filter.mp hy).2 (fun i => decide (i ∈ a)) (by
        intro e he
        rcases Finset.mem_union.mp he with he | he
        · obtain ⟨hi,hj,_⟩ := mem_edges.mp (hsub he)
          simp [hi,hj]
        · obtain ⟨hi,hj,_⟩ := mem_edges.mp (hh he)
          simp [(Finset.mem_sdiff.mp hi).2,(Finset.mem_sdiff.mp hj).2])
      simpa [hx] using hl
    · exact fun hy => Finset.mem_filter.mpr
        ⟨ha hy, link_mono Finset.subset_union_left (hsp x hx y hy)⟩

theorem disjoint_side (hh : h ⊆ edges (s \ a)) : Disjoint (edges a) h := by
  exact Finset.disjoint_left.mpr fun _ he he' =>
    (Finset.mem_sdiff.mp (mem_edges.mp (hh he')).1).2 (mem_edges.mp he).1

end
end PolymerGas.Cluster
