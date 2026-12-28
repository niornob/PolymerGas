import PolymerGas.Point.SquareAgreement

/-! Agreement on all available edge queries recovers a connected square profile from any root. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N L : ℕ} [NeZero L] {x y z : Profile N 2 L} {b : Link 2 L}
    {a w : Vtx 2 L} {c d : Tile 2 L}
variable {v k Δ : ℕ} {r i j : TorusSite 2 L} {s : Finset (Profile N 2 L)}

theorem square_common_step (h : SquareAgreement r s) (hi : SquareCommon s i)
    (hm : (squareGraph L).meet i j) (hx : x ∈ s) (hj : live x j) :
    SquareCommon s j := by
  rcases j with a | b | c
  · refine ⟨?_,fun _ hy _ hz => square_common_vertex h hi hm hy hz⟩
    intro y hy
    change y.vertex a ≠ 0
    rw [square_common_vertex h hi hm hy hx]
    exact hj
  · exact ⟨fun _ hy => (square_live (square_common_link h hi hm hx hy)).mp hj,
      fun _ _ _ _ => rfl⟩
  · refine ⟨?_,fun _ hy _ hz => square_common_tile h hi hm hy hz⟩
    intro y hy
    change y.tile c ≠ 0
    rw [square_common_tile h hi hm hy hx]
    exact hj

theorem square_common_path (h : SquareAgreement r s) (hx : x ∈ s) (hi : live x i) :
    SquareCommon s i := by
  have hp := (h.valid x hx).1.2 i ((mem_footprint x i).mpr hi)
  clear hi
  induction hp with
  | refl => exact ⟨fun y hy => (mem_footprint y r).mp (h.valid y hy).1.1,h.initial⟩
  | tail _ e ih => exact square_common_step h ih e.2.2 hx ((mem_footprint _ _).mp e.2.1)

theorem square_profile_unique (h : SquareAgreement r s) (hx : x ∈ s) (hy : y ∈ s) : x = y := by
  have hl (a : Vtx 2 L) : x.vertex a = y.vertex a := by
    by_cases hn : x.vertex a = 0
    · have he : y.vertex a = 0 := by
        by_contra hg
        exact (square_common_path (i := .inl a) h hy hg).1 x hx hn
      exact hn.trans he.symm
    · exact (square_common_path (i := .inl a) h hx hn).2 x hx y hy
  have he : x.links = y.links := by
    ext b
    exact ⟨fun hb => (square_common_path (i := .inr (.inl b)) h hx hb).1 y hy,
      fun hb => (square_common_path (i := .inr (.inl b)) h hy hb).1 x hx⟩
  have hf (c : Tile 2 L) : x.tile c = y.tile c := by
    by_cases hn : x.tile c = 0
    · have hz : y.tile c = 0 := by
        by_contra hg
        exact (square_common_path (i := .inr (.inr c)) h hy hg).1 x hx hn
      exact hn.trans hz.symm
    · exact (square_common_path (i := .inr (.inr c)) h hx hn).2 x hx y hy
  have hv := funext hl
  have ht := funext hf
  cases x
  cases y
  simp_all only

theorem square_separates (hs : ∀ x ∈ s, SquareRoot r x)
    (hr : ∀ x ∈ s, ∀ y ∈ s, centerValue x r = centerValue y r) :
    ∀ t ⊆ s, 1 < t.card → ∃ b, Varies (squareSurvey r) t b := by
  intro t ht hn
  by_contra h
  have ha : SquareAgreement r t :=
    ⟨fun x hx => hs x (ht hx),fun x hx y hy => hr x (ht hx) y (ht hy),
      h⟩
  exact (not_le_of_gt hn) (Finset.card_le_one.mpr (fun _ hx _ hy => square_profile_unique ha hx hy))

end
end PolymerGas.Point
