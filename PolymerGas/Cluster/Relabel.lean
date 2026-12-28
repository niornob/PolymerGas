import PolymerGas.Cluster.Graph
import Mathlib.Data.Finset.Preimage

/-! Increasing reindexing transports the ordered edge convention exactly. -/

namespace PolymerGas.Cluster
open scoped Classical
noncomputable section

variable {V W P : Type} [LinearOrder V] [LinearOrder W] (f : V ↪o W)

abbrev liftEdge := f.toEmbedding.prodMap f.toEmbedding

theorem edges_map (s : Finset V) :
    edges (s.map f.toEmbedding) = (edges s).map (liftEdge f) := by
  rw [edges, ← Finset.prodMap_map_product, Finset.filter_map]
  apply congrArg (Finset.map (liftEdge f))
  ext e
  simp only [edges, Finset.mem_filter, Function.comp_apply]
  exact and_congr_right fun _ => (show f e.1 < f e.2 ↔ e.1 < e.2 from f.lt_iff_lt)

theorem spans_map (s : Finset V) (g : Finset (V × V)) :
    Spans (s.map f.toEmbedding) (g.map (liftEdge f)) ↔ Spans s g := by
  constructor
  · intro h x hx y hy c hc
    let d := Function.extend f c (fun _ => false)
    have hd (i : V) : d (f i) = c i := f.injective.extend_apply _ _ i
    rw [← hd, ← hd]
    apply h (f x) (Finset.mem_map_of_mem _ hx) (f y) (Finset.mem_map_of_mem _ hy) d
    intro e he
    obtain ⟨e,he₀,rfl⟩ := Finset.mem_map.mp he
    change d (f e.1) = d (f e.2)
    rw [hd, hd, hc e he₀]
  · intro h x hx y hy c hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact h i hi j hj (c ∘ f) (fun e he => hc (liftEdge f e) (Finset.mem_map_of_mem _ he))

theorem factor_map (ζ : P → P → ℂ) (u : W → P) (s : Finset V) :
    factor ζ u (s.map f.toEmbedding) = factor ζ (u ∘ f) s := by
  rw [factor, edges_map, Finset.prod_map]
  rfl

theorem phi_map (ζ : P → P → ℂ) (u : W → P) (s : Finset V) :
    phi ζ u (s.map f.toEmbedding) = phi ζ (u ∘ f) s := by
  simp only [phi, Finset.map_nonempty]
  split
  · symm
    refine Finset.sum_bij (fun g _ => g.map (liftEdge f)) ?_ ?_ ?_ ?_
    · intro g hg
      rw [mem_connected, edges_map, Finset.map_subset_map, spans_map]
      exact mem_connected.mp hg
    · exact fun _ _ _ _ h => Finset.map_injective _ h
    · intro g hg
      rw [mem_connected, edges_map, Finset.subset_map_iff] at hg
      obtain ⟨⟨t,ht,rfl⟩,hsp⟩ := hg
      exact ⟨t,mem_connected.mpr ⟨ht,(spans_map f s t).mp hsp⟩,rfl⟩
    · intro g _
      rw [Finset.prod_map]
      rfl
  · rfl

end
end PolymerGas.Cluster
