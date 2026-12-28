import PolymerGas.Duality.Raw
import PolymerGas.Duality.Reflection
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.LinearAlgebra.Isomorphisms

/-! Local zero modes and image cardinalities in the duality normalization. -/

namespace PolymerGas.Duality
open Gas Matrix
noncomputable section

theorem scalar_balance {a b k l x y c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : x / a = y / b) (he : k * b ^ 2 = l * a ^ 2) :
    x / (c / a * k) = y / (c / b * l) := by
  have hd : c / a * k / a = c / b * l / b := by
    rw [show c / a * k / a = c * k / a ^ 2 by ring,
      show c / b * l / b = c * l / b ^ 2 by ring,
      div_eq_div_iff (pow_ne_zero 2 ha) (pow_ne_zero 2 hb), mul_assoc, he, mul_assoc]
  calc
    _ = x / a / (c / a * k / a) := (div_div_div_cancel_right₀ ha _ _).symm
    _ = y / b / (c / b * l / b) := by rw [h, hd]
    _ = _ := div_div_div_cancel_right₀ hb _ _

variable {N : ℕ} [NeZero N] {I C : Type} [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]
variable (D : (I → ZMod N) →ₗ[ZMod N] (C → ZMod N))
    (B : (C → ZMod N) →ₗ[ZMod N] (I → ZMod N))
    (W : C → ZMod N → ℂ) (V : I → ZMod N → ℂ)
    (q : C → ZMod N) (r : I → ZMod N)

omit [DecidableEq I] [DecidableEq C] in
theorem prefactor_scale :
    prefactor W V =
      ((∏ i, W i 0) * ∏ j, Fourier.transform N (V j) 0) / scale N I := by
  simp only [prefactor, coeff, neg_zero, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, scale, mul_div_assoc]

omit [DecidableEq I] [DecidableEq C] in
theorem dual_prefactor_scale :
    prefactor (reflected V) (forward W) =
      ((∏ i, W i 0) * ∏ j, Fourier.transform N (V j) 0) / scale N C := by
  rw [prefactor_scale]
  simp only [reflected, forward, Fourier.transform_sq, neg_zero]
  rw [mul_comm (∏ j, Fourier.transform N (V j) 0)]

omit [DecidableEq I] [DecidableEq C] [Fintype I] [Fintype C] in
theorem dual_admissible (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ j, Fourier.transform N (V j) 0 ≠ 0) :
    (∀ i, reflected V i 0 ≠ 0) ∧ (∀ j, Fourier.transform N (forward W j) 0 ≠ 0) := by
  simp only [reflected, forward, Fourier.transform_sq, neg_zero]
  exact ⟨hv, hw⟩

omit [DecidableEq C] [Fintype C] in
theorem kernel_image :
    N ^ Fintype.card I = Nat.card (LinearMap.ker D) * Nat.card (LinearMap.range D) := by
  have h := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker D)
  rw [Nat.card_congr (LinearMap.quotKerEquivRange D).toEquiv] at h
  simpa only [Nat.card_eq_fintype_card (α := I → ZMod N), Fintype.card_fun, ZMod.card] using h

end
end PolymerGas.Duality
