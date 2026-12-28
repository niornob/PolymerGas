import PolymerGas.Point.Agreement

/-! Induction along occupied paths recovers every profile from its answers, with any of the three root types. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k f Δ : ℕ} [NeZero L] {r : TorusSite D L} {z : Profile N D L}
    {s : Finset (Profile N D L)} {i j : TorusSite D L} {x y : Profile N D L}

theorem common_step (h : Agreement r v k f s) (hi : CommonSite s i)
    (hm : (spatialGraph D L).meet i j) (hx : x ∈ s) (hj : live x j) :
    CommonSite s j := by
  rcases j with a | b | c
  · refine ⟨?_,fun _ hy _ hz => common_vertex h hi hm hy hz⟩
    intro y hy
    change y.vertex a ≠ 0
    rw [common_vertex h hi hm hy hx]
    exact hj
  · exact ⟨fun _ hy => (answer_live (common_link h hi hm hx hy)).mp hj,
      fun _ _ _ _ => rfl⟩
  · refine ⟨?_,fun _ _ _ _ => rfl⟩
    intro y hy
    change y.tile c ≠ 0
    rw [common_tile h hi hm hy hx]
    exact hj

theorem common_path (h : Agreement r v k f s) (hx : x ∈ s) (hi : live x i) :
    CommonSite s i := by
  have hp := (h.valid x hx).rooted.2 i ((mem_footprint x i).mpr hi)
  clear hi
  induction hp with
  | refl => exact ⟨fun y hy => (mem_footprint y r).mp (h.valid y hy).rooted.1,h.initial⟩
  | tail _ e ih => exact common_step h ih e.2.2 hx ((mem_footprint _ _).mp e.2.1)

theorem profile_unique (h : Agreement r v k f s) (hx : x ∈ s) (hy : y ∈ s) : x = y := by
  have hl (a : Vtx D L) : x.vertex a = y.vertex a := by
    by_cases hn : x.vertex a = 0
    · have he : y.vertex a = 0 := by
        by_contra hg
        exact (common_path (i := .inl a) h hy hg).1 x hx hn
      exact hn.trans he.symm
    · exact (common_path (i := .inl a) h hx hn).2 x hx y hy
  have he : x.links = y.links := by
    ext b
    exact ⟨fun hb => (common_path (i := .inr (.inl b)) h hx hb).1 y hy,
      fun hb => (common_path (i := .inr (.inl b)) h hy hb).1 x hx⟩
  have hf (c : Tile D L) : x.tile c = y.tile c := by
    by_cases hn : x.tile c = 0
    · have hz : y.tile c = 0 := by
        by_contra hg
        exact (common_path (i := .inr (.inr c)) h hy hg).1 x hx hn
      exact hn.trans hz.symm
    · exact common_tile h (common_path (i := .inr (.inr c)) h hx hn)
        ((spatialGraph D L).self _) hx hy
  have hv := funext hl
  have ht := funext hf
  cases x
  cases y
  simp_all only

theorem profile_separates (hs : ∀ x ∈ s, RootProfile r v k f x)
    (hr : ∀ x ∈ s, ∀ y ∈ s, rootValue x r = rootValue y r) :
    Separates (linkSurvey r) (tileSurvey r) s := by
  intro t ht hn
  by_contra h
  have ha : Agreement r v k f t :=
    ⟨fun x hx => hs x (ht hx),fun x hx y hy => hr x (ht hx) y (ht hy),
      fun e => h (.inl e),fun e => h (.inr e)⟩
  exact (not_le_of_gt hn) (Finset.card_le_one.mpr (fun _ hx _ hy => profile_unique ha hx hy))

end
end PolymerGas.Point
