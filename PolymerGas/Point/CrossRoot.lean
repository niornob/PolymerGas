import PolymerGas.Point.ContactRoot
import PolymerGas.Point.PointLink
import PolymerGas.Point.HitBox

/-! A nontrivial interaction always has an occupied root near the relevant part of the test support. -/

namespace PolymerGas.Point
open Cubical Gas Matrix ZMod
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {a x : TorusField N D L}

omit [NeZero N] in
theorem cross_location (F : Fillings x) (h : crossTerm a F ≠ 0) : Located a x := by
  by_cases he : magnetic a ⬝ᵥ F.surface = 0
  · have hh : F.primitive ⬝ᵥ current a ≠ 0 := by simpa [crossTerm,he] using h
    obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    have hw : F.primitive b ≠ 0 := fun h => hb (mul_eq_zero_of_left h _)
    have hn : current a b ≠ 0 := fun h => hb (mul_eq_zero_of_right _ h)
    obtain ⟨c,hc,hr⟩ := primitive_hit F hw
    refine ⟨.inr (.inl b),core_test ?_,.inr (.inr c),magnetic_active hc,hr⟩
    exact Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,current_active hn⟩))
  · obtain ⟨c,_,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hm : magnetic a c ≠ 0 := fun h => hc (mul_eq_zero_of_left h _)
    have hf : F.surface c ≠ 0 := fun h => hc (mul_eq_zero_of_right _ h)
    obtain ⟨b,hb,hr⟩ := surface_hit F hf
    refine ⟨.inr (.inr c),core_test ?_,.inr (.inl b),current_active hb,hr⟩
    exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩))

theorem interaction_location (F : Fillings x) (ha : Legal (torus (ZMod N) D L) a)
    (hx : Legal (torus (ZMod N) D L) x) (h : interaction a F ≠ 1) : Located a x := by
  by_cases hc : (spatialGraph D L).Apart a x
  · apply cross_location F
    intro he
    exact h (by rw [interaction,if_pos hc,he,AddChar.map_zero_eq_one])
  · exact contact_location ha hx hc

end
end PolymerGas.Point
