import PolymerGas.Point.Factorization
import PolymerGas.Cubical.Decompose

/-! An inactive edge forces the same vertex label at both endpoints, including across the periodic seam. -/

namespace PolymerGas.Point
open Cubical
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero L]

theorem equal_endpoints (l : Cell D L 0 → ZMod N) (b : Cell D L ((0:ℤ)+1))
    (h : (torus (ZMod N) D L).d 0 l b = 0)
    (a z : Cell D L 0) (ha : IsFace a.val b.val) (hz : IsFace z.val b.val) :
    l a = l z := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show b.val.2.card = 1 by have := b.property; omega)
  have he := torus_d (ZMod N) 0 (Cubical.extend l) b
  have hf : (fun a : (torus (ZMod N) D L).cell 0 => Cubical.extend l a.val) = l := funext (extend_cell l)
  rw [hf,h,diff,Finset.sum_eq_single i] at he
  · have hc : coeff (ZMod N) b.val.2 i = 1 := by
      have hh : ({i} : Finset (Fin D)).filter (fun j => j < i) = ∅ := by ext; simp; grind
      simp [hi,coeff,hh]
    rw [hc,one_mul,eq_comm,sub_eq_zero] at he
    have ho (w : Cell D L 0) (hw : IsFace w.val b.val) :
        l w = Cubical.extend l (face b.val i 0) := by
      obtain ⟨j,t,ht⟩ := facet_form w b hw
      have hj : j.val = i := by simpa [hi] using j.property
      rw [← extend_cell l w,ht,hj]
      cases t
      · rfl
      · exact he
    exact (ho a ha).trans (ho z hz).symm
  · intro j _ hj
    simp [coeff,hi,hj]
  · simp

theorem inactive_equal (x : Field (torus (ZMod N) D L)) (hx : Legal (torus (ZMod N) D L) x)
    (b : Cell D L ((0:ℤ)+1)) (hb : b ∉ edgesOf (torus (ZMod N) D L) x)
    (a z : Cell D L 0) (ha : IsFace a.val b.val) (hz : IsFace z.val b.val) :
    labels (torus (ZMod N) D L) x a = labels (torus (ZMod N) D L) x z := by
  apply equal_endpoints _ b _ a z ha hz
  rw [← hx.shift]
  simp only [edgesOf,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hb
  exact congrArg (fun m : Mark N => m.2.1) hb

end
end PolymerGas.Point
