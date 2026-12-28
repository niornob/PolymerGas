import PolymerGas.Point.Profile
import PolymerGas.Point.QueryBudget
import PolymerGas.Point.Survey

/-! Only occupied edges and faces lead to face queries. The root is always an available query. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k f Δ : ℕ} [NeZero L] {r : TorusSite D L} {z : Profile N D L}

def coreSites (z : Profile N D L) : Finset (TorusSite D L) :=
  (∅ : Finset (Vtx D L)).disjSum (z.links.disjSum (occupied z.tile))

theorem footprint_eq (z : Profile N D L) :
    footprint z = (occupied z.vertex).disjSum (z.links.disjSum (occupied z.tile)) := by
  ext i
  rcases i with a | b | c <;> simp [mem_footprint,live,occupied]

theorem footprint_card (h : RootProfile r v k f z) : (footprint z).card = v+k+f := by
  rw [footprint_eq,Finset.card_disjSum,Finset.card_disjSum,h.vertices,h.edges,h.faces,add_assoc]

theorem core_card (h : RootProfile r v k f z) : (coreSites z).card = k+f := by
  simp [coreSites,h.edges,h.faces]

theorem face_leader {i : TorusSite D L} {c : Tile D L} (hi : live z i)
    (hm : (spatialGraph D L).meet i (.inr (.inr c))) : i ∈ coreSites z := by
  rcases i with a | b | e
  · exact (vertex_face a c hm).elim
  · exact Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hi)
  · exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))

theorem reached_neighbor {I : Type} [Fintype I] [DecidableEq I] {G : Contact I}
    {s : Finset I} {a i : I} (hr : G.Rooted a s) (hi : i ∈ s) :
    i = a ∨ ∃ j ∈ s, G.meet j i ∧ i ≠ j := by
  induction hr.2 i hi with
  | refl => exact .inl rfl
  | @tail j b _ e ih =>
    by_cases h : b = j
    · subst b
      exact ih e.1
    · exact .inr ⟨j,e.1,e.2.2,h⟩

def linkSurvey (r : TorusSite D L) : Survey (Profile N D L) (Link D L) (ZMod N × ZMod N) :=
  ⟨fun x => Finset.univ.filter fun b =>
    Sum.inr (.inl b) ∈ queries (spatialGraph D L) r (footprint x),linkAnswer⟩

def tileSurvey (r : TorusSite D L) : Survey (Profile N D L) (Tile D L) (ZMod N) :=
  ⟨fun x => Finset.univ.filter fun c =>
    Sum.inr (.inr c) ∈ queries (spatialGraph D L) r (coreSites x),tileAnswer⟩

theorem link_seen (h : RootProfile r v k f z) (b : Link D L) (hb : b ∈ z.links) :
    b ∈ (linkSurvey r).pool z := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases reached_neighbor h.rooted ((mem_footprint z (.inr (.inl b))).mpr hb) with he | ⟨j,hj,hm,hn⟩
  · exact Finset.mem_insert.mpr (.inl he)
  · exact query_neighbor _ hj hm hn

theorem tile_seen (h : RootProfile r v k f z) (c : Tile D L) (hc : z.tile c ≠ 0) :
    c ∈ (tileSurvey r).pool z := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases reached_neighbor h.rooted ((mem_footprint z (.inr (.inr c))).mpr hc) with he | ⟨j,hj,hm,hn⟩
  · exact Finset.mem_insert.mpr (.inl he)
  · exact query_neighbor _ (face_leader ((mem_footprint _ _).mp hj) hm) hm hn

end
end PolymerGas.Point
