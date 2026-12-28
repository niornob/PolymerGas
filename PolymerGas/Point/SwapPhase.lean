import PolymerGas.Point.Exchange
import PolymerGas.Point.Fits

/-! The exchange preserves the product of the two Weyl ordering phases. -/

namespace PolymerGas.Point
open Gas Matrix
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (x y : Field X)
    (u v : ZMod M → Layer X)

omit [NeZero N] in
theorem empty_of_zero (hu : Fits X x u) {b : X.cell ((0:ℤ)+1)}
    (hb : x (.inr (.inl b)) = 0) : edgeAt X u b = emptyHistory (Slots M) N := by
  have he := hu.2 b
  rw [hb] at he
  exact (suits_zero _).mp he

theorem phase_empty (b : X.cell ((0:ℤ)+1)) (h : edgeAt X u b = emptyHistory (Slots M) N) :
    edgePhase X u b = 1 :=
  inactive_phase X u b (fun he => (mem_active X u b).mp he h)

theorem swap_phase {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y)
    (hu : Fits X x u) (hv : Fits X y v) (b : X.cell ((0:ℤ)+1)) :
    edgePhase X u b * edgePhase X v b =
      edgePhase X (mix X x u v) b * edgePhase X (mix X x v u) b := by
  by_cases hx : x (.inr (.inl b)) ≠ 0
  · have hy : y (.inr (.inl b)) = 0 := by_contra fun hn => ha _ _ hx hn (G.self _)
    have he := empty_of_zero X y v hv hy
    rw [phase_empty X v b he,phase_empty X (mix X x v u) b (by rw [mix_edges,if_pos hx,he])]
    congr 1
    refine phase_local X u _ b (by rw [mix_edges,if_pos hx]) fun a h => ?_
    rw [mix_stars,if_pos (show starRegion X x a from .inr ⟨b,h,hx⟩)]
  · have he := empty_of_zero X x u hu (not_not.mp hx)
    rw [phase_empty X u b he,phase_empty X (mix X x v u) b (by rw [mix_edges,if_neg hx,he]),
      one_mul,mul_one]
    by_cases hy : y (.inr (.inl b)) = 0
    · have h := empty_of_zero X y v hv hy
      rw [phase_empty X v b h,phase_empty X (mix X x u v) b (by rw [mix_edges,if_neg hx,h])]
    refine phase_local X v _ b (by rw [mix_edges,if_neg hx]) fun a h => ?_
    rw [mix_stars,if_neg]
    rintro (ha' | ⟨e,he',hne⟩)
    · exact ha _ _ ha' hy (hG.shift b _ _ h rfl)
    · exact ha _ _ hne hy (hG.boundary a _ _ he' h)

theorem ordering_all : orderingPhase X u = ∏ b, edgePhase X u b := by
  simp only [orderingPhase,dotProduct,Gas.char_sum,Pi.neg_apply,edgePhase]
  exact Finset.prod_comm

end
end PolymerGas.Point
