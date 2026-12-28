import PolymerGas.Point.Frontier

/-! The two padded query lengths have different dependence on the number of charged vertices. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N D L v k f Δ : ℕ} [NeZero L] {r : TorusSite D L} {z : Profile N D L}

theorem link_successes (h : RootProfile r v k f z) :
    successes (linkSurvey r) z = z.links := by
  ext b
  rw [successes,Finset.mem_filter]
  change (_ ∧ linkAnswer z b ≠ none) ↔ _
  by_cases hb : b ∈ z.links
  · exact iff_of_true ⟨link_seen h b hb,by simp [linkAnswer,hb]⟩ hb
  · simp [linkAnswer,hb]

theorem tile_successes (h : RootProfile r v k f z) :
    successes (tileSurvey r) z = occupied z.tile := by
  ext c
  rw [successes,Finset.mem_filter]
  change (_ ∧ tileAnswer z c ≠ none) ↔ _
  by_cases hc : z.tile c = 0
  · simp [tileAnswer,occupied,hc]
  · exact iff_of_true ⟨tile_seen h c hc,by simp [tileAnswer,hc]⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)

theorem filter_pool {I J : Type} [Fintype I] [DecidableEq J] (s : Finset J)
    (e : I → J) (he : Function.Injective e) :
    (Finset.univ.filter fun i => e i ∈ s).card ≤ s.card :=
  Finset.card_le_card_of_injOn e (fun _ hi => (Finset.mem_filter.mp hi).2) he.injOn

theorem links_within (hd : (spatialGraph D L).DegreeLE Δ) {s : Finset (Profile N D L)}
    (hs : ∀ x ∈ s, RootProfile r v k f x) :
    Within (linkSurvey r) s (Δ * (v+k+f) + 1) k := by
  intro x hx
  refine ⟨?_,(congrArg Finset.card (link_successes (hs x hx))).trans (hs x hx).edges⟩
  have hc := queries_card _ hd r (footprint x)
  rw [footprint_card (hs x hx)] at hc
  exact (filter_pool (queries (spatialGraph D L) r (footprint x))
    (fun b : Link D L => Sum.inr (.inl b))
    (fun _ _ he => Sum.inl.inj (Sum.inr.inj he))).trans hc

theorem tiles_within (hd : (spatialGraph D L).DegreeLE Δ) {s : Finset (Profile N D L)}
    (hs : ∀ x ∈ s, RootProfile r v k f x) :
    Within (tileSurvey r) s (Δ * (k+f) + 1) f := by
  intro x hx
  refine ⟨?_,(congrArg Finset.card (tile_successes (hs x hx))).trans (hs x hx).faces⟩
  have hc := queries_card _ hd r (coreSites x)
  rw [core_card (hs x hx)] at hc
  exact (filter_pool (queries (spatialGraph D L) r (coreSites x))
    (fun c : Tile D L => Sum.inr (.inr c))
    (fun _ _ he => Sum.inr.inj (Sum.inr.inj he))).trans hc

end
end PolymerGas.Point
