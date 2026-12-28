import PolymerGas

open PolymerGas ZMod Matrix AddChar

#print Spacetime.differential
#print Spacetime.product
#print Spacetime.productDual
#print Gas.closedSum

#check Spacetime.product_d
#check Spacetime.product_vartheta
#check Spacetime.product_electric
#check Spacetime.product_magnetic
#check Gas.closed_at
#check Trace.background_closed

#print Spacetime.product_d
#print Spacetime.product_vartheta
#print Spacetime.product_electric
#print Spacetime.product_magnetic
#print Gas.closed_at
#print Trace.background_closed

#print axioms Spacetime.product_d
#print axioms Spacetime.product_vartheta
#print axioms Spacetime.product_electric
#print axioms Spacetime.product_magnetic
#print axioms Gas.closed_at
#print axioms Trace.background_closed

#print Gas.flatSum
#print Gas.magneticClass
#print Gas.electricClass
#print Gas.magneticDiff
#print Gas.electricDiff
#print Gas.normalized

#check Gas.restrict_sum
#check Gas.full_sum_zero
#check Gas.flatSum_zero
#check Gas.flatSum_image
#check Gas.annihilator
#check Gas.Xi_empty
#check Gas.Xi_affine
#check Gas.Xi_electric_zero
#check Gas.magneticDiff_val
#check Gas.electricDiff_val
#check Gas.magneticClass_iff
#check Gas.electricClass_iff
#check Gas.magnetic_solvable
#check Gas.Xi_linking
#check Gas.closed

#print Gas.restrict_sum
#print Gas.full_sum_zero
#print Gas.flatSum_zero
#print Gas.flatSum_image
#print Gas.annihilator
#print Gas.Xi_empty
#print Gas.Xi_affine
#print Gas.Xi_electric_zero
#print Gas.magneticDiff_val
#print Gas.electricDiff_val
#print Gas.magneticClass_iff
#print Gas.electricClass_iff
#print Gas.magnetic_solvable
#print Gas.Xi_linking
#print Gas.closed

#print axioms Gas.restrict_sum
#print axioms Gas.full_sum_zero
#print axioms Gas.flatSum_zero
#print axioms Gas.flatSum_image
#print axioms Gas.annihilator
#print axioms Gas.Xi_empty
#print axioms Gas.Xi_affine
#print axioms Gas.Xi_electric_zero
#print axioms Gas.magneticDiff_val
#print axioms Gas.electricDiff_val
#print axioms Gas.magneticClass_iff
#print axioms Gas.electricClass_iff
#print axioms Gas.magnetic_solvable
#print axioms Gas.Xi_linking
#print axioms Gas.closed

example (f : ZMod 4 → ℂ) : (∑ x : {_x : ZMod 4 // False}, f x.val) = 0 := by
  rw [← Gas.restrict_sum]
  simp

namespace ModFour

private abbrev Col := Unit → ZMod 4
private def twice : Col →ₗ[ZMod 4] Col := (2 : ZMod 4) • LinearMap.id

private theorem adj (x y : Col) : twice x ⬝ᵥ y = x ⬝ᵥ twice y := by
  change ((2 : ZMod 4) • x) ⬝ᵥ y = x ⬝ᵥ ((2 : ZMod 4) • y)
  rw [smul_dotProduct, dotProduct_smul]

private theorem odd : (fun _ => (1 : ZMod 4)) ∉ LinearMap.range twice := by
  rintro ⟨x, hx⟩
  have hh : (2 : ZMod 4) * x () = 1 := congrFun hx ()
  exact (show ∀ z : ZMod 4, 2 * z ≠ 1 by decide) _ hh

-- Odd magnetic target, then odd electric frequency on the flat kernel.
example : Gas.Xi twice 0 0 (fun _ => 1) 0 = 0 :=
  Gas.Xi_empty twice _ _ _ _ (by simpa using odd)

example : Gas.flatSum twice (fun _ => 1) = 0 := Gas.flatSum_zero twice twice adj _ odd

example : ¬ (∀ x, twice x = 0 → x ⬝ᵥ (fun _ => 1) = 0) :=
  mt (Gas.annihilator twice twice adj _).mp odd

private theorem twoSolutions : Nat.card (LinearMap.ker twice) = 2 := by
  change Nat.card {x : Col // twice x = 0} = 2
  rw [Nat.card_eq_fintype_card]
  decide

private theorem sign : stdAddChar (2 : ZMod 4) = -1 := by
  have h : stdAddChar (2 : ZMod 4) ^ 2 = 1 := by
    rw [sq, ← map_add_eq_mul, show (2 : ZMod 4) + 2 = 0 by decide, map_zero_eq_one]
  refine (sq_eq_one_iff.mp h).resolve_left ?_
  rw [← (stdAddChar (N := 4)).map_zero_eq_one, injective_stdAddChar.eq_iff]
  decide

-- The two solutions x = 1,3 each contribute −1 at frequency 2.
example : Gas.Xi twice 0 (fun _ => 2) (fun _ => 2) 0 = -2 := by
  have ht : twice (fun _ => 1) = (fun _ => 2) - (0 : Col) := by
    funext x
    change (2 : ZMod 4) * 1 = 2 - 0
    simp
  rw [Gas.Xi_affine _ _ _ _ _ _ ht,
    Gas.flatSum_image twice twice adj _ ⟨_, ht⟩, twoSolutions]
  simp [dotProduct, sign]

end ModFour

-- A genuine linking sign, distinguishable from its inverse at N = 4.
namespace LinkSign
open scoped Classical

private abbrev X := TimeCircle.circle (ZMod 4) 2
private abbrev Y := TimeCircle.dual (ZMod 4) 2
private noncomputable def t : Y.Col (-1+1) :=
  fun i => if i.val = 0 then 1 else 0
private noncomputable def s : X.Col (-1+1+1) :=
  fun i => if i.val = 0 then 1 else 0

private noncomputable def m : Gas.magneticClass Y (-1) 0 :=
  ⟨Y.boundary (-1+1) t, t, by rw [sub_zero]⟩
private noncomputable def e : Gas.electricClass X (-1) 0 :=
  ⟨X.boundary (-1+1) s, s, by rw [sub_zero]⟩

example : Gas.Xi (X.d (-1+1)) (Y.vartheta (-1+1+1) 0) 0 (Y.vartheta (-1+1+1) m.val) e.val =
    stdAddChar (1 : ZMod 4) * (Nat.card (LinearMap.ker (X.d (-1+1))) : ℂ) := by
  have ht : (Y.presentation (-1)).bd t = (Gas.magneticDiff Y (-1) 0 m).val := by
    apply Subtype.ext
    rw [Gas.magneticDiff_val, sub_zero]
    rfl
  have hs : (X.presentation (-1)).bd s = (Gas.electricDiff X (-1) 0 e).val := by
    apply Subtype.ext
    rw [Gas.electricDiff_val, sub_zero]
    rfl
  rw [Gas.Xi_linking Y (-1) 0 0 m e,
    ((Y.intersections (-1)).boundary_linking _ _ t s ht hs).1, ← ht]
  congr 2

end LinkSign

-- Test the product instance at the one-edge time circle, including the lowest degree.
example (φ : Spacetime.Col (TimeCircle.circle (ZMod 4) 2) (-1) 1) :
    (Spacetime.product (TimeCircle.circle (ZMod 4) 2) 1).d (-1) φ =
      Spacetime.D (TimeCircle.circle (ZMod 4) 2) (-1) 1 φ :=
  Spacetime.product_d _ _ _ _

#check (Spacetime.productDual (TimeCircle.circle (ZMod 4) 2) 1).linking (-1)
#check (Spacetime.productDual (TimeCircle.circle (ZMod 3) 2) 2).complexIso
