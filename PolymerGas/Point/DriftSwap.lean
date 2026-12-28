import PolymerGas.Point.FaceMix
import PolymerGas.Point.SwapWeight

/-! Moving the entire face history with every selected edge preserves the two drift factors. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (x y : Field X)
    (u v : ZMod M → Layer X) (p q : FacePowers X M)

omit [NeZero N] in
theorem face_pair_mix {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y) :
    faceCharge X p = flux X x ∧ faceCharge X q = flux X y ↔
    faceCharge X (faceMix X x p q) = flux X (x+y) ∧ faceCharge X (faceMix X x q p) = flux X 0 := by
  simp only [funext_iff,← forall_and]
  apply forall_congr'
  intro c
  rw [face_mix_charge,face_mix_charge]
  by_cases hr : faceRegion X x c
  · have hy : y (.inr (.inr c)) = 0 := by
      obtain ⟨i,hi,hx⟩ := hr
      exact by_contra fun hn => ha _ _ hx hn (hG.face c _ _ hi rfl)
    simp only [if_pos hr,flux,Pi.add_apply,Pi.zero_apply,hy,add_zero]
  · have hx : x (.inr (.inr c)) = 0 :=
      by_contra fun hn => hr ⟨.inr (.inr c),rfl,hn⟩
    simp only [if_neg hr,flux,Pi.add_apply,Pi.zero_apply,hx,zero_add,and_comm]

theorem drift_empty (b : X.cell ((0:ℤ)+1)) (h : edgeAt X u b = emptyHistory (Slots M) N) :
    driftEdge X u p b = 1 :=
  drift_inactive X u p b (fun he => (mem_active X u b).mp he h)

theorem drift_all : driftPhase X u p = ∏ b, driftEdge X u p b := by
  rw [drift_edges]
  exact Finset.prod_subset (Finset.subset_univ _) (fun b _ h => drift_inactive X u p b h)

theorem drift_swap {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y)
    (hu : Fits X x u) (hv : Fits X y v) (b : X.cell ((0:ℤ)+1)) :
    driftEdge X u p b * driftEdge X v q b =
      driftEdge X (mix X x u v) (faceMix X x p q) b *
      driftEdge X (mix X x v u) (faceMix X x q p) b := by
  by_cases hx : x (.inr (.inl b)) ≠ 0
  · have hy : y (.inr (.inl b)) = 0 := by_contra fun hn => ha _ _ hx hn (G.self _)
    have he := empty_of_zero X y v hv hy
    rw [drift_empty X v q b he,drift_empty X (mix X x v u) _ b (by rw [mix_edges,if_pos hx,he])]
    congr 1
    refine drift_edge_local X u p _ _ b (by rw [mix_edges,if_pos hx]) fun c h i => ?_
    exact (if_pos (show faceRegion X x c from ⟨.inr (.inl b),h,hx⟩)).symm
  · have he := empty_of_zero X x u hu (not_not.mp hx)
    rw [drift_empty X u p b he,drift_empty X (mix X x v u) _ b (by rw [mix_edges,if_neg hx,he]),
      one_mul,mul_one]
    by_cases hy : y (.inr (.inl b)) = 0
    · have h := empty_of_zero X y v hv hy
      rw [drift_empty X v q b h,drift_empty X (mix X x u v) _ b (by rw [mix_edges,if_neg hx,h])]
    refine drift_edge_local X v q _ _ b (by rw [mix_edges,if_neg hx]) fun c h i => ?_
    have hn : ¬ faceRegion X x c := by
      rintro ⟨j,hj,hxj⟩
      exact ha _ _ hxj hy (hG.face c _ _ hj h)
    exact (if_neg hn).symm

end
end PolymerGas.Point
