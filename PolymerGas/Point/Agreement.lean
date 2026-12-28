import PolymerGas.Point.Frontier
import PolymerGas.Point.Known

/-! If no available question distinguishes two candidates, a common occupied site fixes all its edge and face answers. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k f Δ : ℕ} [NeZero L] {r : TorusSite D L} {z : Profile N D L}
    {s : Finset (Profile N D L)} {i j : TorusSite D L} {x y : Profile N D L}

def CommonSite (s : Finset (Profile N D L)) (i : TorusSite D L) :=
  (∀ x ∈ s, live x i) ∧ ∀ x ∈ s, ∀ y ∈ s, rootValue x i = rootValue y i

structure Agreement (r : TorusSite D L) (v k f : ℕ) (s : Finset (Profile N D L)) : Prop where
  valid : ∀ x ∈ s, RootProfile r v k f x
  initial : ∀ x ∈ s, ∀ y ∈ s, rootValue x r = rootValue y r
  links : ¬ ∃ b, Varies (linkSurvey r) s b
  tiles : ¬ ∃ c, Varies (tileSurvey r) s c

theorem common_link (h : Agreement r v k f s) (hi : CommonSite s i)
    {b : Link D L} (hm : (spatialGraph D L).meet i (.inr (.inl b)))
    (hx : x ∈ s) (hy : y ∈ s) : linkAnswer x b = linkAnswer y b := by
  by_contra hn
  refine h.links ⟨b,?_,x,hx,y,hy,hn⟩
  intro z hz
  by_cases he : Sum.inr (Sum.inl b) = i
  · subst i
    exact link_seen (h.valid z hz) b (hi.1 z hz)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,query_neighbor _
      ((mem_footprint z i).mpr (hi.1 z hz)) hm he⟩

theorem common_tile (h : Agreement r v k f s) (hi : CommonSite s i)
    {c : Tile D L} (hm : (spatialGraph D L).meet i (.inr (.inr c)))
    (hx : x ∈ s) (hy : y ∈ s) : x.tile c = y.tile c := by
  apply answer_flux
  by_contra hn
  refine h.tiles ⟨c,?_,x,hx,y,hy,hn⟩
  intro z hz
  by_cases he : Sum.inr (Sum.inr c) = i
  · subst i
    exact tile_seen (h.valid z hz) c (hi.1 z hz)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      query_neighbor _ (face_leader (hi.1 z hz) hm) hm he⟩

theorem common_vertex (h : Agreement r v k f s) (hi : CommonSite s i)
    {a : Vtx D L} (hm : (spatialGraph D L).meet i (.inl a))
    (hx : x ∈ s) (hy : y ∈ s) : x.vertex a = y.vertex a := by
  rcases i with w | b | c
  · rcases vertices_meet w a hm with rfl | ⟨b,hw,ha⟩
    · exact hi.2 x hx y hy
    · exact cross_edge (h.valid x hx) (h.valid y hy) hw ha
        (common_link h hi (endpoint_meet hw) hx hy) (hi.2 x hx y hy)
  · have ha := vertex_edge a b ((spatialGraph D L).symm hm)
    exact answer_label (common_link h hi ((spatialGraph D L).self _) hx hy) (hi.1 x hx) ha
  · exact (vertex_face a c ((spatialGraph D L).symm hm)).elim

end
end PolymerGas.Point
