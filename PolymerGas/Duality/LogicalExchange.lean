import PolymerGas.Duality.Stabilizers
import PolymerGas.Quantum.Logicals

/-! Logical exchange written using the Appendix B chain identification.
At the operator level neither identity needs a closure condition. -/
namespace PolymerGas.Duality.SpatialPair
open Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s)

def reversePair : SpatialPair Y X s p where
  lower := P.upper.symm
  middle := P.middle.symm
  upper := P.lower.symm
  lower_inc a b := by
    simpa using (P.upper_inc (P.middle.symm b) (P.upper.symm a)).symm
  upper_inc b c := by
    simpa using (P.lower_inc (P.lower.symm c) (P.middle.symm b)).symm

def asDual (Z : Dual Y) (ν : X.Col (p+1)) : Z.Col (s+1) :=
  (Z.vartheta (s+1)).symm (ν ∘ P.middle.symm)

omit [NeZero N] in
theorem asDual_cycle (Z : Dual Y) (ν : X.Col (p+1)) (h : X.boundary p ν = 0) :
    Z.boundary (s+1) (P.asDual Z ν) = 0 := by
  apply (Z.vartheta (s+1+1)).injective
  rw [← Z.map_boundary, asDual, LinearEquiv.apply_symm_apply, map_zero]
  funext j
  obtain ⟨a,rfl⟩ := P.lower.surjective j
  have he := congrFun h a
  rw [Cellular.d_apply]
  rw [Cellular.boundary_apply] at he
  refine Eq.trans ?_ he
  symm
  apply Fintype.sum_equiv P.middle
  intro b
  simp [P.lower_inc]

theorem D_wilson (Z : Dual Y) (ν : X.Col (p+1)) :
    P.D (wilson X p ν) = thooft s Z (P.asDual Z ν) := by
  rw [D, wilson, operator_clock, thooft, asDual, LinearEquiv.apply_symm_apply]
  rfl

theorem D_thooft (Z : Dual X) (μ : Y.Col (s+1)) :
    P.D (thooft p Z (P.reversePair.asDual Z μ)) = wilson Y s μ := by
  rw [D, thooft, operator_shift, asDual, LinearEquiv.apply_symm_apply, wilson]
  apply congrArg clock
  funext j
  change (-1 : ZMod N)^(p+1) * ((-1)^(p+1) * μ (P.middle (P.middle.symm j))) = μ j
  rw [Equiv.apply_symm_apply, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

end
end PolymerGas.Duality.SpatialPair
