import PolymerGas.Cubical.Arc
import PolymerGas.Trace.Cyclic

/-! A cyclic path with prescribed row-minus-column shifts is fixed by its initial value. -/

namespace PolymerGas.Point
open Cubical
open scoped Classical
noncomputable section

variable {M : ℕ} [NeZero M] {A : Type} [CommRing A] (d : ZMod M → A)

def trajectory (a : A) (i : ZMod M) := a - arc d i

theorem path_iff (s : ZMod M → A) :
    (∀ i, s i - s (i+1) = d i) ↔
      (∑ i, d i) = 0 ∧ s = trajectory d (s 0) := by
  constructor
  · intro hs
    have hc : ∑ i, s (i+1) = ∑ i, s i := Equiv.sum_comp (Equiv.addRight 1) s
    constructor
    · simp_rw [← hs]
      rw [Finset.sum_sub_distrib,hc,sub_self]
    · funext i
      have ha := arc_diff (fun j => -s j) i
      simp only [neg_sub_neg,hs] at ha
      rw [trajectory,ha]
      abel
  · rintro ⟨hd,h⟩ i
    conv_lhs => rw [h]
    rw [trajectory,trajectory,sub_sub_sub_cancel_left,arc_step,hd,ite_self,sub_zero]

theorem path_sum [Fintype A] [DecidableEq A] (w : ZMod M → A → ℂ) :
    (∑ s : ZMod M → A, ∏ i, if s i - s (i+1) = d i then w i (s i) else 0) =
      if ∑ i, d i = 0 then ∑ a : A, ∏ i, w i (trajectory d a i) else 0 := by
  have ht (a : A) : trajectory d a 0 = a := by simp [trajectory,arc]
  have hi : Function.Injective (trajectory d) := fun a b h =>
    (ht a).symm.trans ((congrFun h 0).trans (ht b))
  have hz (s : ZMod M → A) (h : ¬ ∀ i, s i - s (i+1) = d i) :
      (∏ i, if s i - s (i+1) = d i then w i (s i) else 0) = 0 := by
    push Not at h
    obtain ⟨i,he⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg he)
  split
  · next hd =>
      symm
      refine Fintype.sum_of_injective (trajectory d) hi _ _ ?_ ?_
      · intro s hs
        exact hz s (fun h => hs ⟨s 0,((path_iff d s).mp h).2.symm⟩)
      · intro a
        have h := (path_iff d (trajectory d a)).mpr ⟨hd,by rw [ht]⟩
        exact Finset.prod_congr rfl fun i _ => (if_pos (h i)).symm
  · next hd =>
      exact Finset.sum_eq_zero fun s _ => hz s (fun h => hd ((path_iff d s).mp h).1)

end
end PolymerGas.Point
