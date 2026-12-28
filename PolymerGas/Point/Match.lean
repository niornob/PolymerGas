import PolymerGas.Point.Exchange
import PolymerGas.Point.Fits

/-! Exchanging histories sends compatible constraints to the assembled field and the vacuum. -/

namespace PolymerGas.Point
open Gas
open scoped Classical
noncomputable section

variable {N M : ℕ} [NeZero N] [NeZero M] (X : Cellular (ZMod N)) (x y : Field X)
    (u v : ZMod M → Layer X)

omit [NeZero N] in
theorem fits_pair :
    Fits X x u ∧ Fits X y v ↔
      (∀ a, (∑ i, starAt X u a i) = labels X x a ∧ (∑ i, starAt X v a i) = labels X y a) ∧
      (∀ b, suits (x (.inr (.inl b))) (edgeAt X u b) ∧
        suits (y (.inr (.inl b))) (edgeAt X v b)) := by
  simp only [Fits,forall_and]
  tauto

omit [NeZero N] in
theorem fits_mix {G : Contact (Site X)} (hG : LocalGraph X G) (ha : G.Apart x y) :
    Fits X x u ∧ Fits X y v ↔ Fits X (x+y) (mix X x u v) ∧ Fits X 0 (mix X x v u) := by
  rw [fits_pair,fits_pair]
  apply and_congr
  · apply forall_congr'
    intro a
    by_cases hr : starRegion X x a
    · simp only [mix_stars,if_pos hr,labels,Pi.add_apply,Pi.zero_apply,
        region_clear X x y hG ha hr,add_zero]
    · have h : x (.inl a) = 0 := by_contra fun hn => hr (.inl hn)
      simp only [mix_stars,if_neg hr,labels,Pi.add_apply,Pi.zero_apply,h,zero_add,and_comm]
  · apply forall_congr'
    intro b
    by_cases h : x (.inr (.inl b)) ≠ 0
    · have k : y (.inr (.inl b)) = 0 := by_contra fun hn => ha _ _ h hn (G.self _)
      simp only [mix_edges,if_pos h,Pi.add_apply,Pi.zero_apply,k,add_zero]
    · simp [mix_edges,not_not.mp h,and_comm]

end
end PolymerGas.Point
