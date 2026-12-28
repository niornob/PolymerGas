import PolymerGas.Duality.Probabilities

/-! The exact transfer product in the absence of source modes. -/
namespace PolymerGas.Gauge
open Matrix Quantum Duality
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)

def energy := Hx X p J 0 + Hz X p K 0

theorem no_sources_commute : Commute (Hz X p K 0) (Hx X p J 0) := by
  simp only [Hz, Hx, hamiltonian, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
  apply Commute.neg_left
  apply Commute.neg_right
  apply Commute.sum_left
  intro c _
  apply Commute.sum_right
  intro a _
  apply Commute.smul_left
  apply Commute.smul_right
  unfold average
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.sum_left
  intro m _
  apply Commute.sum_right
  intro n _
  have h : Commute (Quantum.star X p a) (plaquette X p c) := checks_commute X p a c
  exact h.symm.pow_pow _ _

theorem exact_step (τ : ℂ) :
    transfer X p τ J K 0 0 = NormedSpace.exp ((-τ) • energy X p J K) := by
  rw [transfer, energy, add_comm (Hx X p J 0), smul_add]
  exact (Matrix.exp_add_of_commute _ _
    (((no_sources_commute X p J K).smul_left _).smul_right _)).symm

theorem exact_trotter (M : ℕ) [NeZero M] (β : ℂ) :
    transfer X p (β / M) J K 0 0 ^ M = NormedSpace.exp ((-β) • energy X p J K) := by
  rw [exact_step, ← Matrix.exp_nsmul, ← smul_assoc, nsmul_eq_mul, mul_neg,
    mul_div_cancel₀ _ (NeZero.ne (M : ℂ))]

/-- The factor left by the electric checks on any diagonal entry. -/
def electricFactor (β : ℂ) := ∑ n, vertical X p β J 0 0 n

def boltzmann (β : ℂ) (φ : X.Col (p+1)) :=
  Complex.exp (β * ∑ c, K c * delta (X.d (p+1) φ c))

theorem diagonal_entry (β : ℂ) (φ : X.Col (p+1)) :
    NormedSpace.exp ((-β) • energy X p J K) φ φ =
      boltzmann X p K β φ * electricFactor X p J β := by
  rw [← exact_step, transfer_apply, sub_self]
  have hw : horizontal X p β K 0 φ = boltzmann X p K β φ := by
    simp only [horizontal, Wpar, Vpar, modes, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, mul_zero, Complex.exp_zero, Finset.prod_const_one, mul_one]
    rw [boltzmann, Finset.mul_sum, Complex.exp_sum]
    simp only [mul_assoc]
  rw [hw]
  rfl

theorem trace_factor (β : ℂ) :
    trace (NormedSpace.exp ((-β) • energy X p J K)) =
      (∑ φ, boltzmann X p K β φ) * electricFactor X p J β := by
  rw [Matrix.trace, Finset.sum_mul]
  exact Finset.sum_congr rfl fun φ _ => diagonal_entry X p J K β φ

end
end PolymerGas.Gauge
