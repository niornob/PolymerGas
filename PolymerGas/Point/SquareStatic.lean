import PolymerGas.Point.SquareGraph

/-! At fixed root a connected component without active edges is specified by one nonzero label. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {r : TorusSite 2 L} {z : Profile N 2 L}

theorem static_form (h : SquareRoot r z) (he : z.links = ∅) :
    centerValue z r ≠ 0 ∧
    (∀ a, z.vertex a = if vertexSide r then centerValue z r else 0) ∧
    (∀ c, z.tile c = if vertexSide r then 0 else centerValue z r) := by
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := square_static h.2 he
  have hr := (mem_footprint _ _).mp h.1.1
  rcases r with a | b | c
  · refine ⟨hr,fun w => (hj w).trans (hj a).symm,fun d => ?_⟩
    change z.tile d = 0
    by_contra hn
    have hh := square_same_side h he (i := .inr (.inr d)) ((mem_footprint _ _).mpr hn)
    cases hh
  · change b ∈ z.links at hr
    rw [he] at hr
    exact (Finset.notMem_empty b hr).elim
  · refine ⟨hr,fun w => ?_,fun d => (hk d).trans (hk c).symm⟩
    change z.vertex w = 0
    by_contra hn
    have hh := square_same_side h he (i := .inl w) ((mem_footprint _ _).mpr hn)
    cases hh

theorem static_centers (h : SquareRoot r z) (he : z.links = ∅) :
    centers z = L^2 := by
  obtain ⟨hn,hv,hf⟩ := static_form h he
  cases hs : vertexSide r
  · have hc : Fintype.card (Tile 2 L) = L^2 := by
      simpa using card_cell 2 L 2
    simp [centers,occupied,hv,hf,hs,hn,hc]
  · have hc : Fintype.card (Vtx 2 L) = L^2 := by
      simpa using card_cell 2 L 0
    simp [centers,occupied,hv,hf,hs,hn,hc]

theorem static_square_card [NeZero N] (S : Finset (Profile N 2 L))
    (hS : ∀ z ∈ S, SquareRoot r z) (he : ∀ z ∈ S, z.links = ∅) : S.card ≤ N-1 := by
  let w := fun z : Profile N 2 L => centerValue z r
  have hi : Set.InjOn w S := by
    intro x hx y hy hh
    obtain ⟨_,hv,hf⟩ := static_form (hS x hx) (he x hx)
    obtain ⟨_,hv',hf'⟩ := static_form (hS y hy) (he y hy)
    change centerValue x r = centerValue y r at hh
    apply (profileEquiv N 2 L).injective
    refine Prod.ext (funext fun a => ?_) (Prod.ext ((he x hx).trans (he y hy).symm)
      (funext fun c => ?_))
    · exact (hv a).trans (by rw [hh]; exact (hv' a).symm)
    · exact (hf c).trans (by rw [hh]; exact (hf' c).symm)
  have hm : Set.MapsTo w S (Finset.univ.erase (0 : ZMod N)) := fun z hz =>
    Finset.mem_erase.mpr ⟨(static_form (hS z hz) (he z hz)).1,Finset.mem_univ _⟩
  simpa [ZMod.card] using Finset.card_le_card_of_injOn w hm hi

end
end PolymerGas.Point
