import PolymerGas.Duality.ProductChains
import PolymerGas.Duality.ReverseTime

/-! Align the complementary product with the original slice numbering.
A primal slab crosses a dual horizontal cell. A primal slice crosses the
incoming dual slab, with a sign reversal when spatial dimension is even. -/
namespace PolymerGas.Duality
open Spacetime
noncomputable section

variable {R : Type} [CommRing R] {X : Cellular R} (Y : Dual X) (d M : ℕ) [NeZero M]

def aligned (p q : ℤ) (h : p+q+1 = d) :
    (productDual X M).Col p ≃ₗ[R] Col (physical Y d) q M :=
  (pushDual Y d M p q h).trans (alignTime (physical Y d) q M d)

theorem aligned_boundary (p q : ℤ) (h : p+1+(q+1) = d) (z : (productDual X M).Col p) :
    (product (physical Y d) M).boundary q (aligned Y d M p (q+1) (by omega) z) =
      aligned Y d M (p+1) q (by omega) ((productDual X M).boundary p z) := by
  exact (align_boundary (physical Y d) q M d
    (pushDual Y d M p (q+1) (by omega) z)).trans
      (congrArg (alignTime (physical Y d) q M d) (push_boundary Y d M p q h z))

theorem aligned_horizontal (p q : ℤ) (h : p+q+1 = d) (z : (productDual X M).Col p)
    (i : ZMod M) (a : X.cell p) :
    aligned Y d M p q h z (.inl (i,matching Y d p (q+1) (by omega) a)) =
      z (.inr (i,a)) := by
  have he := pushDual_apply Y d M p q h z (.inr (i,a))
  change pushDual Y d M p q h z
    (.inl (faceTime d M i,matching Y d p (q+1) (by omega) a)) = _ at he
  by_cases hd : d%2 = 1
  · rw [aligned,LinearEquiv.trans_apply,alignTime,if_pos hd]
    rw [faceTime,if_pos hd] at he
    exact he
  · rw [aligned,LinearEquiv.trans_apply,alignTime,if_neg hd]
    rw [faceTime,if_neg hd] at he
    exact he

theorem aligned_vertical (p q : ℤ) (h : p+q+1 = d) (z : (productDual X M).Col p)
    (i : ZMod M) (b : X.cell (p+1)) :
    aligned Y d M p q h z (.inr (i-1,matching Y d (p+1) q (by omega) b)) =
      if d%2 = 1 then z (.inl (i,b)) else -z (.inl (i,b)) := by
  have he := pushDual_apply Y d M p q h z (.inl (i,b))
  let a := matching Y d (p+1) q (by omega) b
  change pushDual Y d M p q h z (.inr (slabTime d M i,a)) = _ at he
  by_cases hd : d%2 = 1
  · rw [aligned,LinearEquiv.trans_apply,alignTime,if_pos hd,if_pos hd]
    rw [slabTime,if_pos hd] at he
    rw [sub_eq_add_neg]
    exact he
  · rw [aligned,LinearEquiv.trans_apply,alignTime,if_neg hd,if_neg hd]
    rw [slabTime,if_neg hd] at he
    change -pushDual Y d M p q h z (.inr (-(i-1)-1,a)) = _
    rw [show -(i-1)-1 = -i by abel]
    exact congrArg Neg.neg he

end
end PolymerGas.Duality
