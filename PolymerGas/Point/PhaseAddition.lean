import PolymerGas.Point.TotalTests

/-! A filled field multiplies the phase of a legal total by the internal and cross characters. If a global test fails, both sides vanish. -/

namespace PolymerGas.Point
open Gas Cubical Matrix ZMod
open scoped Classical
noncomputable section

variable {N D L : ℕ} [NeZero N] [NeZero L] {a x : TorusField N D L}

theorem phase_add_filled (F : Fillings x)
    (ha : Legal (torus (ZMod N) D L) a) (hx : Legal (torus (ZMod N) D L) x)
    (hu : Legal (torus (ZMod N) D L) (a+x)) :
    phase (a+x) = phase a * phase x * stdAddChar (crossTerm a F) := by
  by_cases h : BoundsBoth a
  · obtain ⟨B,hB⟩ := h.2
    change Tile D L → ZMod N at B
    have hh := ((bounds_add a F).mpr h).1
    have hb : (torus (ZMod N) D L).boundary (0+1) (B + F.surface) = current (a+x) := by
      rw [map_add,hB,F.boundary,current_add]
    rw [phase_surface hu hh hb,phase_surface ha h.1 hB,magnetic_add,cross_split F hB,
      AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    exact congrArg (fun z => stdAddChar (magnetic a ⬝ᵥ B) * z * stdAddChar (crossTerm a F))
      (internal_phase F hx).symm
  · rw [failed_tests (mt (bounds_add a F).mp h),failed_tests h,zero_mul,zero_mul]

omit [NeZero N] in
theorem cross_add (a b : TorusField N D L) (F : Fillings x) :
    crossTerm (a+b) F = crossTerm a F + crossTerm b F := by
  rw [crossTerm,crossTerm,crossTerm,current_add,magnetic_add,add_dotProduct,dotProduct_add]
  abel

theorem cross_product (s : Finset (TorusField N D L)) (F : Fillings x) :
    stdAddChar (crossTerm (∑ a ∈ s, a) F) = ∏ a ∈ s, stdAddChar (crossTerm a F) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : crossTerm 0 F = 0 := by
      have hh := cross_add 0 0 F
      rw [zero_add] at hh
      exact (add_left_cancel ((add_zero _).trans hh)).symm
    rw [Finset.sum_empty,Finset.prod_empty,he,AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha,cross_add,AddChar.map_add_eq_mul,ih]

end
end PolymerGas.Point
