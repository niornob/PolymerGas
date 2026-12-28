import PolymerGas.Duality.Time
import PolymerGas.Quantum.Weyl

/-! Signs for spatial labels. The degree parameters here are physical. -/
namespace PolymerGas.Duality
open Matrix
noncomputable section
variable {N : ℕ} {I J : Type} (e : I ≃ J) (p q : ℕ)

def labels (x : I → ZMod N) : J → ZMod N :=
  fun j => (-1 : ZMod N)^p * x (e.symm j)

def rowLabels (N : ℕ) : (J → ZMod N) ≃ (I → ZMod N) where
  toFun r := fun i => -((-1 : ZMod N)^q) * r (e i)
  invFun x := fun j => -((-1 : ZMod N)^q) * x (e.symm j)
  left_inv r := by
    funext j
    dsimp only
    rw [e.apply_symm_apply, ← mul_assoc, neg_mul_neg, ← mul_pow, neg_mul_neg,
      one_mul, one_pow, one_mul]
  right_inv x := by
    funext i
    dsimp only
    rw [e.symm_apply_apply, ← mul_assoc, neg_mul_neg, ← mul_pow, neg_mul_neg,
      one_mul, one_pow, one_mul]

theorem row_sub (r : J → ZMod N) (x : I → ZMod N) :
    rowLabels e q N (r - labels e q x) = rowLabels e q N r + x := by
  funext i
  change -((-1 : ZMod N)^q) * (r (e i) - (-1)^q * x (e.symm (e i))) =
      -((-1 : ZMod N)^q) * r (e i) + x i
  rw [e.symm_apply_apply, mul_sub, ← mul_assoc, neg_mul _ ((-1 : ZMod N)^q), ← mul_pow, neg_mul_neg,
    one_mul, one_pow, neg_one_mul, sub_neg_eq_add]

theorem row_dot [Fintype I] [Fintype J] (r : J → ZMod N) (x : I → ZMod N) :
    rowLabels e q N r ⬝ᵥ (if (p+q)%2 = 1 then x else -x) =
      r ⬝ᵥ labels e p x := by
  apply Fintype.sum_equiv e
  intro i
  change -((-1 : ZMod N)^q) * r (e i) * _ = r (e i) * ((-1)^p * x (e.symm (e i)))
  rw [e.symm_apply_apply, index_parity p q]
  split
  · ring
  · rw [Pi.neg_apply]
    ring

end
end PolymerGas.Duality
