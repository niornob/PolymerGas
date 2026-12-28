import PolymerGas.Geometry.JoinChain

/-! Reflection sends the oriented edge at i to minus the edge at −i−1. -/
namespace PolymerGas.Duality
open Spacetime Cubical
noncomputable section

variable {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) (M : ℕ)

def reflectTime (z : Col X p M) : Col X p M :=
  levels X p (fun i => hor X p z (-i)) (fun i => -vert X p z (-i-1))

theorem reflect_hor (z : Col X p M) (i : ZMod M) :
    hor X p (reflectTime X p M z) i = hor X p z (-i) := rfl

theorem reflect_vert (z : Col X p M) (i : ZMod M) :
    vert X p (reflectTime X p M z) i = -vert X p z (-i-1) := rfl

theorem reflect_twice (z : Col X p M) :
    reflectTime X p M (reflectTime X p M z) = z := by
  apply col_ext X p M
  · intro i
    rw [reflect_hor,reflect_hor,neg_neg]
  · intro i
    rw [reflect_vert,reflect_vert,neg_neg,show -(-i-1)-1 = i by abel]

def timeReflection : Col X p M ≃ₗ[R] Col X p M where
  toFun := reflectTime X p M
  invFun := reflectTime X p M
  left_inv := reflect_twice X p M
  right_inv := reflect_twice X p M
  map_add' x y := by
    funext c
    rcases c with ⟨i,b⟩ | ⟨i,a⟩
    · rfl
    · exact neg_add _ _
  map_smul' r x := by
    funext c
    rcases c with ⟨i,b⟩ | ⟨i,a⟩
    · rfl
    · exact (smul_neg r (x (.inr (-i-1,a)))).symm

def alignTime (d : ℕ) : Col X p M ≃ₗ[R] Col X p M :=
  if d % 2 = 1 then LinearEquiv.refl _ _ else timeReflection X p M

variable [NeZero M]

theorem reflect_boundary (z : Col X (p+1) M) :
    (product X M).boundary p (reflectTime X (p+1) M z) =
      reflectTime X p M ((product X M).boundary p z) := by
  apply col_ext X p M
  · intro i
    rw [boundary_hor,reflect_hor,reflect_vert,reflect_vert,reflect_hor,boundary_hor,
      show -(i-1)-1 = -i by abel,neg_sub_neg]
  · intro i
    rw [boundary_vert,reflect_vert,reflect_vert,boundary_vert,map_neg]

theorem align_boundary (d : ℕ) (z : Col X (p+1) M) :
    (product X M).boundary p (alignTime X (p+1) M d z) =
      alignTime X p M d ((product X M).boundary p z) := by
  unfold alignTime
  split
  · rfl
  · exact reflect_boundary X p M z

end
end PolymerGas.Duality
