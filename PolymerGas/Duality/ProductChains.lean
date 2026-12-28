import PolymerGas.Duality.ProductPair
import PolymerGas.Geometry.HomLift

/-! Transport dual labels, boundaries and cycles to chains on the product
of the physically graded dual with time. -/
namespace PolymerGas.Duality
open Spacetime
noncomputable section

variable {R : Type} [CommRing R] {X : Cellular R} (Y : Dual X) (d M : ℕ) [NeZero M]

def pushDual (p q : ℤ) (h : p+q+1 = d) :
    (productDual X M).Col p ≃ₗ[R] (product (physical Y d) M).Col q :=
  LinearEquiv.funCongrLeft R R (productPair Y d M p q h).symm

theorem pushDual_apply (p q : ℤ) (h : p+q+1 = d) (x : (productDual X M).Col p)
    (a : Cell X p M) :
    pushDual Y d M p q h x (productPair Y d M p q h a) = x a := by
  change x ((productPair Y d M p q h).symm _) = _
  rw [Equiv.symm_apply_apply]

theorem push_boundary (p q : ℤ) (h : p+1+(q+1) = d) (x : (productDual X M).Col p) :
    (product (physical Y d) M).boundary q (pushDual Y d M p (q+1) (by omega) x) =
      pushDual Y d M (p+1) q (by omega) ((productDual X M).boundary p x) := by
  funext b
  obtain ⟨a,rfl⟩ := (productPair Y d M (p+1) q (by omega)).surjective b
  rw [pushDual_apply,Cellular.boundary_apply]
  change _ = ∑ c : Cell X p M, (product X M).bd p c a * x c
  symm
  apply Fintype.sum_equiv (productPair Y d M p (q+1) (by omega))
  intro c
  rw [pushDual_apply,product_transpose Y d M p q h]

theorem push_cycle_iff (p q : ℤ) (h : p+1+(q+1) = d) (x : (productDual X M).Col p) :
    (product (physical Y d) M).boundary q (pushDual Y d M p (q+1) (by omega) x) = 0 ↔
      (productDual X M).boundary p x = 0 := by
  rw [push_boundary Y d M p q h,LinearEquiv.map_eq_zero_iff]

def pushCycles (p q : ℤ) (h : p+1+1+1+(q+1) = d) :
    ((productDual X M).presentation p).Cycle ≃ₗ[R]
      ((product (physical Y d) M).presentation q).Cycle := by
  let e := pushDual Y d M (p+1+1) (q+1) (by omega)
  refine
    { toFun := fun x => ⟨e x.val,(push_cycle_iff Y d M (p+1+1) q h _).mpr x.property⟩
      invFun := fun y => ⟨e.symm y.val,?_⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (e.map_add x.val y.val)
      map_smul' := fun r x => Subtype.ext (e.map_smul r x.val) }
  apply (push_cycle_iff Y d M (p+1+1) q h _).mp
  change (product (physical Y d) M).boundary q (e (e.symm y.val)) = 0
  rw [e.apply_symm_apply]
  exact y.property

theorem push_filling (p q : ℤ) (h : p+1+1+1+(q+1) = d)
    (x : ((productDual X M).presentation p).Fill) :
    pushCycles Y d M p q h (((productDual X M).presentation p).bd x) =
      ((product (physical Y d) M).presentation q).bd
        (pushDual Y d M (p+1) (q+1+1) (by omega) x) :=
  Subtype.ext (push_boundary Y d M (p+1) (q+1) (by omega) x).symm

end
end PolymerGas.Duality
