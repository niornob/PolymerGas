import PolymerGas.Gauge.ZeroTwist
import PolymerGas.Gauge.Static

/-! Spectral insertion on every time slice shifts the magnetic checks. -/
namespace PolymerGas.Gauge
open Matrix Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) (ξ : X.Col (p+1+1))

def shiftedHz := -(∑ c, K c • spectral (plaquette X p c) (-ξ c))

theorem shifted_commute : Commute (shiftedHz X p K ξ) (Hx X p J 0) := by
  simp only [shiftedHz, Hx, hamiltonian, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
  apply Commute.neg_left
  apply Commute.neg_right
  apply Commute.sum_left
  intro c _
  apply Commute.sum_right
  intro a _
  apply Commute.smul_left
  apply Commute.smul_right
  unfold spectral average
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.sum_left
  intro m _
  apply Commute.sum_right
  intro n _
  apply Commute.smul_left
  have h : Commute (Quantum.star X p a) (plaquette X p c) := checks_commute X p a c
  exact h.symm.pow_pow _ _

def shiftedScore (φ : X.Col (p+1)) :=
  ∑ c, K c * delta (X.d (p+1) φ c + ξ c)

theorem shifted_basis (φ : X.Col (p+1)) :
    shiftedHz X p K ξ *ᵥ Pi.single φ 1 =
      (-shiftedScore X p K ξ φ) • (Pi.single φ 1 : State X p) := by
  rw [shiftedHz, neg_mulVec, neg_smul, sum_mulVec, shiftedScore, Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [smul_mulVec, spectral_eigen _ _ _ _ (plaquette_basis p c φ), smul_smul, delta]
  simp only [add_eq_zero_iff_eq_neg]

theorem shifted_kernel (τ : ℂ) :
    Um X p τ K ξ * NormedSpace.exp ((-τ) • Hz X p K 0) =
      NormedSpace.exp ((-τ) • shiftedHz X p K ξ) := by
  rw [Um_kernel]
  apply Matrix.ext_of_mulVec_single
  intro φ
  have he := exp_mulVec ((-τ) • shiftedHz X p K ξ) (Pi.single φ 1)
    (τ * shiftedScore X p K ξ φ)
    (by rw [smul_mulVec, shifted_basis, smul_smul, neg_mul_neg])
  rw [he, diagonal_mulVec_single, mul_one]
  simp only [Vpar, modes, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
    Complex.exp_zero, Finset.prod_const_one, mul_one, shiftedScore, Finset.mul_sum,
    Complex.exp_sum, Wpar, mul_assoc]
  funext ψ
  by_cases h : ψ = φ
  · subst ψ
    simp
  · simp [h]

def twistedStep (τ : ℂ) :=
  Um X p τ K ξ * NormedSpace.exp ((-τ) • Hz X p K 0) *
    Ue X p τ J 0 * NormedSpace.exp ((-τ) • Hx X p J 0)

theorem shifted_step (τ : ℂ) :
    twistedStep X p J K ξ τ =
      NormedSpace.exp ((-τ) • (shiftedHz X p K ξ + Hx X p J 0)) := by
  rw [twistedStep, electric_zero, mul_one, shifted_kernel, smul_add]
  exact (Matrix.exp_add_of_commute _ _
    (((shifted_commute X p J K ξ).smul_left _).smul_right _)).symm

theorem shifted_power (M : ℕ) [NeZero M] (β : ℂ) :
    twistedStep X p J K ξ (β / M) ^ M = twistedStep X p J K ξ β := by
  rw [shifted_step, shifted_step, ← Matrix.exp_nsmul, ← smul_assoc, nsmul_eq_mul, mul_neg,
    mul_div_cancel₀ _ (NeZero.ne (M : ℂ))]

theorem twisted_diagonal (β : ℂ) (φ : X.Col (p+1)) :
    twistedStep X p J K ξ β φ φ =
      Complex.exp (β * shiftedScore X p K ξ φ) * electricFactor X p J β := by
  rw [twistedStep, electric_zero, mul_one, Um_kernel, diagonal_mul, Hx_kernel, sub_self]
  simp only [Vpar, modes, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
    Complex.exp_zero, Finset.prod_const_one, mul_one, shiftedScore, Finset.mul_sum,
    Complex.exp_sum, Wpar, mul_assoc, electricFactor]

end
end PolymerGas.Gauge
