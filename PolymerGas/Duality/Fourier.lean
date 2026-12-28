import PolymerGas.Duality.Paired
import PolymerGas.Duality.Kernel
import PolymerGas.Duality.Normalization
import PolymerGas.Gas.Closed

/-! Proposition 5.1. The dual side has the same partition sum and
normalization, evaluated on the complementary cell sets. -/

namespace PolymerGas.Duality
open Gas Matrix
open scoped Classical
noncomputable section

section
variable {N : ℕ} [NeZero N] {I C : Type} [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]
variable (D : (I → ZMod N) →ₗ[ZMod N] (C → ZMod N))
    (B : (C → ZMod N) →ₗ[ZMod N] (I → ZMod N))
    (W : C → ZMod N → ℂ) (V : I → ZMod N → ℂ)
    (q : C → ZMod N) (r : I → ZMod N)

theorem image_card (h : ∀ x y, D x ⬝ᵥ y = x ⬝ᵥ B y) :
    Nat.card (LinearMap.range D) = Nat.card (LinearMap.range B) := by
  have hc : Nat.card (LinearMap.ker D) * N ^ Fintype.card C =
      Nat.card (LinearMap.ker B) * N ^ Fintype.card I := by
    exact_mod_cast kernel_balance D B h
  rw [kernel_image B, kernel_image D, ← mul_assoc, ← mul_assoc,
    mul_comm (Nat.card (LinearMap.ker B))] at hc
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos Nat.card_pos Nat.card_pos) hc.symm

def reduced : ℂ :=
  partition D W V q r / (prefactor W V * (Nat.card (LinearMap.ker D) : ℂ))

omit [DecidableEq I] [DecidableEq C] in
theorem denominator_ne (hw : ∀ i, W i 0 ≠ 0) (hv : ∀ j, Fourier.transform N (V j) 0 ≠ 0) :
    prefactor W V * (Nat.card (LinearMap.ker D) : ℂ) ≠ 0 :=
  mul_ne_zero (prefactor_ne_zero W V hw hv) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

private theorem reduced_eq (h : ∀ x y, D x ⬝ᵥ y = x ⬝ᵥ B y) :
    reduced D W V q r = reduced B (reflected V) (forward W) r q := by
  rw [reduced, reduced, prefactor_scale, dual_prefactor_scale]
  apply scalar_balance (scale_ne N I) (scale_ne N C) (raw D B W V q r h)
  rw [scale_sq, scale_sq]
  exact kernel_balance D B h

end

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)}
    (Y : Dual X) (p : ℤ)
    (W : X.cell (p+1) → ZMod N → ℂ) (V : X.cell p → ZMod N → ℂ)
    (q : Y.Col (p+1)) (r : X.Col p)

/-- Returning across the inverse pairing removes both Fourier reflections. -/
theorem bidual_weights :
    (∀ c x, Fourier.transform N (checkV Y p W ((Y.θ (p+1)).symm c)) (-x) = W c x) ∧
    (∀ i x, Fourier.transform N (checkW Y p V ((Y.θ p).symm i)) x = V i x) := by
  constructor
  · intro c x
    change Fourier.transform N (Fourier.transform N (W (Y.θ (p+1) ((Y.θ (p+1)).symm c)))) (-x) = _
    rw [Equiv.apply_symm_apply, twice_reflected]
  · intro i x
    change Fourier.transform N (fun t => Fourier.transform N (V (Y.θ p ((Y.θ p).symm i))) (-t)) x = _
    rw [Equiv.apply_symm_apply, reflected_twice]

theorem paired_reduced :
    reduced (X.boundary p) (reflected V) (forward W) r (Y.vartheta (p+1) q) =
      reduced (Y.d p) (checkW Y p V) (checkV Y p W) ((Y.vartheta p).symm r) q := by
  rw [reduced, reduced, paired_partition, paired_prefactor Y, paired_kernel Y]

theorem normalized_duality (hw : ∀ c, W c 0 ≠ 0)
    (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    let w := checkW Y p V
    let v := checkV Y p W
    prefactor W V * (Nat.card (LinearMap.ker (X.d p)) : ℂ) ≠ 0 ∧
    prefactor w v * (Nat.card (LinearMap.ker (Y.d p)) : ℂ) ≠ 0 ∧
    reduced (X.d p) W V (Y.vartheta (p+1) q) r =
      reduced (Y.d p) w v ((Y.vartheta p).symm r) q := by
  intro w v
  obtain ⟨hw', hv'⟩ := dual_admissible W V hw hv
  refine ⟨denominator_ne (X.d p) W V hw hv, denominator_ne (Y.d p) w v
    (fun i => hw' (Y.θ p i)) (fun j => hv' (Y.θ (p+1) j)), ?_⟩
  exact (reduced_eq (X.d p) (X.boundary p) W V _ _ (X.stokes p)).trans
    (paired_reduced Y p W V q r)

/-- Proposition 5.1. No condition on the local weights enters part (i). -/
theorem fixed_charge :
    partition (X.d p) W V (Y.vartheta (p+1) q) r / scale N (X.cell p) =
      partition (Y.d p) (checkW Y p V) (checkV Y p W) ((Y.vartheta p).symm r) q / scale N (Y.cell (p+1)) ∧
    ((∀ c, W c 0 ≠ 0) → (∀ i, Fourier.transform N (V i) 0 ≠ 0) →
      reduced (X.d p) W V (Y.vartheta (p+1) q) r =
        reduced (Y.d p) (checkW Y p V) (checkV Y p W) ((Y.vartheta p).symm r) q) :=
  ⟨raw_duality Y p W V q r, fun hw hv => (normalized_duality Y p W V q r hw hv).2.2⟩

theorem normalized_fixed_charge (q : Y.Col (p+1+1)) (r : X.Col (p+1))
    (W : X.cell (p+1+1) → ZMod N → ℂ) (V : X.cell (p+1) → ZMod N → ℂ)
    (hw : ∀ c, W c 0 ≠ 0) (hv : ∀ i, Fourier.transform N (V i) 0 ≠ 0) :
    normalized Y p q r W V =
      reduced (Y.d (p+1)) (checkW Y (p+1) V) (checkV Y (p+1) W)
        ((Y.vartheta (p+1)).symm r) q :=
  (fixed_charge Y (p+1) W V q r).2 hw hv

end
end PolymerGas.Duality
