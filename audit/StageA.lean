import PolymerGas
import Mathlib.Algebra.Field.ZMod

open PolymerGas

#check Dual.intertwine
#check Dual.complexIso
#check Dual.linking
#check Presentation.choices
#check Intersections.canonicalBilin
#check Intersections.extended_apply
#check card_fiber
#check ZMod.stdAddChar_coe
#check Fourier.transform_apply
#check Fourier.inverse_apply
#check Fourier.delta

#print Dual.intertwine
#print Dual.complexIso
#print Dual.linking

#print axioms Dual.intertwine
#print axioms Dual.complexIso
#print axioms Dual.linking
#print axioms Intersections.canonicalBilin
#print axioms Presentation.choices
#print axioms Cellular.stokes
#print axioms Dual.intersection_stokes
#print axioms card_fiber
#print axioms no_odd_lift
#print axioms TimeCircle.single_edge
#print axioms Fourier.transform_sq
#print axioms Fourier.delta
#print axioms Fourier.inverse_transform
#print axioms Fourier.transform_inverse

-- Verify that the splitting theorem really specializes at a prime modulus.
example (P : Presentation (ZMod 3)) : Nonempty P.Section ∧ Nonempty P.Filling :=
  Presentation.choices P

-- No field instances are needed at modulus four.
#check (TimeCircle.dual (ZMod 4) 2).linking (-1)
#check (TimeCircle.dual (ZMod 4) 2).intertwine 0
#check (TimeCircle.dual (ZMod 2) 1).complexIso

/- A genuinely nonzero pairing. Take the primal edge at 0 and the dual edge
paired with vertex 0. Their two boundaries link with coefficient -1. -/
namespace CompositeCheck

private abbrev X := TimeCircle.circle (ZMod 4) 2
private abbrev Y := TimeCircle.dual (ZMod 4) 2
private abbrev A := Y.presentation (-1)
private abbrev B := X.presentation (-1)
private noncomputable def t : A.Fill :=
  fun i => if i.val = 0 then 1 else 0
private noncomputable def s : B.Fill :=
  fun i => if i.val = 0 then 1 else 0

example : (Y.intersections (-1)).canonical (A.bd.rangeRestrict t) (B.bd.rangeRestrict s) =
    (3 : ZMod 4) := by
  have h := (Y.intersections (-1)).boundary_linking
    (A.bd.rangeRestrict t) (B.bd.rangeRestrict s) t s rfl rfl
  rw [h.1]
  decide

end CompositeCheck
