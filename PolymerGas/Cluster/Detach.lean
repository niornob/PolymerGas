import PolymerGas.Cluster.Kruskal
import PolymerGas.Cluster.Component

/-! Detach the branch containing a specified nonroot position. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {V : Type} [LinearOrder V] {s a : Finset V} {r p v w : V} {t : Finset (V × V)}

def arc (r v : V) : V × V := if r < v then (r,v) else (v,r)

theorem arc_color (c : V → Bool) (r v : V) :
    c (arc r v).1 = c (arc r v).2 ↔ c r = c v := by
  unfold arc
  split <;> simp [eq_comm]

theorem arc_out (hr : r ∉ a) (hv : v ∈ a) :
    arc r v ∉ edges a ∧ arc r v ∉ edges (s \ a) := by
  unfold arc
  split <;> simp [mem_edges, hr, hv]

theorem forest_sub {g : Finset (V × V)} (ht : Forest t) (h : g ⊆ t) : Forest g := by
  intro e he hl
  exact ht e (h he) (link_mono (Finset.erase_subset_erase _ h) hl)

private theorem unique_arc (ht : Forest t) (hr : r ∉ a)
    (hs : Spans a (t ∩ edges a)) (hv : v ∈ a) (hw : w ∈ a)
    (he : arc r v ∈ t) (he' : arc r w ∈ t) : arc r v = arc r w := by
  by_contra hn
  apply ht _ he
  intro c hc
  apply (arc_color c r v).mpr
  have heq := (arc_color c r w).mp (hc _ (Finset.mem_erase.mpr ⟨Ne.symm hn,he'⟩))
  refine heq.trans (hs w hw v hv c ?_)
  intro e he
  obtain ⟨he,ha⟩ := Finset.mem_inter.mp he
  exact hc _ (Finset.mem_erase.mpr ⟨by rintro rfl; exact (arc_out (s := a) hr hv).1 ha,he⟩)

private theorem branch_edges (ht : t ⊆ edges s)
    (ha : a ⊆ s.erase r) (hs : ((t ∩ edges (s.erase r)) \ edges a) ⊆ edges (s.erase r \ a))
    {e : V × V} (he : e ∈ t) :
    e ∈ edges a ∨ e ∈ edges (s \ a) ∨ ∃ v ∈ a, e = arc r v := by
  obtain ⟨hi,hj,hlt⟩ := mem_edges.mp (ht he)
  have hn : r ∉ a := fun h => Finset.notMem_erase _ _ (ha h)
  by_cases h : e ∈ edges a
  · exact Or.inl h
  right
  by_cases h₁ : e.1 = r
  · by_cases hv : e.2 ∈ a
    · exact Or.inr ⟨e.2,hv,by rw [← h₁, arc, if_pos hlt]⟩
    · exact Or.inl (mem_edges.mpr ⟨Finset.mem_sdiff.mpr ⟨hi, h₁ ▸ hn⟩,
        Finset.mem_sdiff.mpr ⟨hj,hv⟩, hlt⟩)
  by_cases h₂ : e.2 = r
  · by_cases hv : e.1 ∈ a
    · exact Or.inr ⟨e.1,hv,by rw [← h₂, arc, if_neg (not_lt.mpr hlt.le)]⟩
    · exact Or.inl (mem_edges.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hv⟩,
        Finset.mem_sdiff.mpr ⟨hj,h₂ ▸ hn⟩,hlt⟩)
  have he' : e ∈ edges (s.erase r) := mem_edges.mpr
    ⟨Finset.mem_erase.mpr ⟨h₁,hi⟩, Finset.mem_erase.mpr ⟨h₂,hj⟩, hlt⟩
  obtain ⟨ha',hb',_⟩ := mem_edges.mp (hs (Finset.mem_sdiff.mpr
    ⟨Finset.mem_inter.mpr ⟨he,he'⟩,h⟩))
  exact Or.inl (mem_edges.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,(Finset.mem_sdiff.mp ha').2⟩,
    Finset.mem_sdiff.mpr ⟨hj,(Finset.mem_sdiff.mp hb').2⟩,hlt⟩)

theorem detach (ht : t ∈ trees s) (hr : r ∈ s) (hp : p ∈ s.erase r) :
    ∃ a ∈ (s.erase r).powerset, p ∈ a ∧ ∃ v ∈ a, ∃ g ∈ trees a, ∃ h ∈ trees (s \ a),
      t = insert (arc r v) (g ∪ h) := by
  obtain ⟨hts,hsp,hf⟩ := mem_trees.mp ht
  let d := t ∩ edges (s.erase r)
  let a := component (s.erase r) p d
  have ha : a ⊆ s.erase r := Finset.filter_subset _ _
  have hn : r ∉ a := fun h => Finset.notMem_erase _ _ (ha h)
  have hpa : p ∈ a := component_mem hp d
  obtain ⟨hg,hs⟩ := component_split (g := d) (x := p) (a := a)
    (s := s.erase r) Finset.inter_subset_right rfl
  have hc : Spans a (t ∩ edges a) := spans_mono (by
    intro e he
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp he).1).1,
      (Finset.mem_inter.mp he).2⟩) (mem_connected.mp hg).2
  have he := fun {e} (hm : e ∈ t) => branch_edges hts ha hs hm
  have hx : ∃ v ∈ a, arc r v ∈ t := by
    by_contra! h
    have hh := hsp r hr p (Finset.mem_of_mem_erase hp) (fun i => decide (i ∈ a)) (by
      intro e hm
      rcases he hm with ha' | hb' | ⟨v,hv,rfl⟩
      · obtain ⟨hi,hj,_⟩ := mem_edges.mp ha'
        simp [hi,hj]
      · obtain ⟨hi,hj,_⟩ := mem_edges.mp hb'
        simp [(Finset.mem_sdiff.mp hi).2,(Finset.mem_sdiff.mp hj).2]
      · exact False.elim (h v hv hm))
    simp [hn,hpa] at hh
  obtain ⟨v,hv,hev⟩ := hx
  have rest : Spans (s \ a) (t ∩ edges (s \ a)) := by
    intro x hxx y hyy c hcc
    let b := fun i => if i ∈ a then c r else c i
    have hb : ∀ e ∈ t, b e.1 = b e.2 := by
      intro e hm
      rcases he hm with ha' | hb' | ⟨w,hw,rfl⟩
      · obtain ⟨hi,hj,_⟩ := mem_edges.mp ha'
        simp [b,hi,hj]
      · obtain ⟨hi,hj,_⟩ := mem_edges.mp hb'
        simpa [b,(Finset.mem_sdiff.mp hi).2,(Finset.mem_sdiff.mp hj).2] using
          hcc e (Finset.mem_inter.mpr ⟨hm,hb'⟩)
      · exact (arc_color b _ _).mpr (by simp [b,hw])
    simpa [b,(Finset.mem_sdiff.mp hxx).2,(Finset.mem_sdiff.mp hyy).2] using
      hsp x (Finset.mem_sdiff.mp hxx).1 y (Finset.mem_sdiff.mp hyy).1 b hb
  refine ⟨a,Finset.mem_powerset.mpr ha,hpa,v,hv,t ∩ edges a,mem_trees.mpr
    ⟨Finset.inter_subset_right,hc,forest_sub hf Finset.inter_subset_left⟩,
    t ∩ edges (s \ a),mem_trees.mpr
    ⟨Finset.inter_subset_right,rest,forest_sub hf Finset.inter_subset_left⟩,?_⟩
  ext e
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
  constructor
  · intro hm
    rcases he hm with ha' | hb' | ⟨w,hw,rfl⟩
    · exact Or.inr (Or.inl ⟨hm,ha'⟩)
    · exact Or.inr (Or.inr ⟨hm,hb'⟩)
    · exact Or.inl (unique_arc hf hn hc hw hv hm hev)
  · rintro (rfl | ⟨h,_⟩ | ⟨h,_⟩) <;> assumption

end
end PolymerGas.Cluster
