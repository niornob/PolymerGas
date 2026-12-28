import PolymerGas.Duality.Resolution

/-! The algebraic measurement ratios are probabilities for Hermitian H. -/
namespace PolymerGas.Duality
open Quantum Matrix
open scoped Classical ComplexOrder
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem gibbs_factor (H : Matrix I I ℂ) (hH : Hᴴ = H) (β : ℝ) :
    ∃ B : Matrix I I ℂ, NormedSpace.exp ((-(β : ℂ)) • H) = B * Bᴴ := by
  let A := (-(β : ℂ) / 2) • H
  have ha : Aᴴ = A := by simp [A, conjTranspose_smul, hH]
  have hs : (-(β : ℂ)) • H = A + A := by
    unfold A
    rw [← add_smul, add_halves]
  exact ⟨NormedSpace.exp A, by rw [hs, Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← Matrix.exp_conjTranspose, ha]⟩

theorem reading_nonneg (H A : Matrix I I ℂ) (hH : Hᴴ = H) (hA : Aᴴ = A)
    (hi : A * A = A) (β : ℝ) : 0 ≤ reading β H A := by
  obtain ⟨B,hB⟩ := gibbs_factor H hH β
  have hd := (posSemidef_self_mul_conjTranspose B).trace_nonneg
  have hn := (posSemidef_conjTranspose_mul_self (A * B)).trace_nonneg
  rw [conjTranspose_mul, hA, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ A A, hi] at hn
  rw [reading, hB, trace_mul_cycle', ← Matrix.mul_assoc]
  obtain ⟨hr,hs⟩ := Complex.nonneg_iff.mp hn
  obtain ⟨ht,hu⟩ := Complex.nonneg_iff.mp hd
  rw [Complex.nonneg_iff, Complex.div_re, Complex.div_im, ← hs, ← hu]
  simp only [zero_mul, mul_zero, add_zero, sub_zero, zero_div, and_true]
  exact div_nonneg (mul_nonneg hr ht) (Complex.normSq_nonneg _)

namespace SpatialPair

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s)
    (H : Op N (X.cell (p+1))) (hH : Hᴴ = H) (β : ℝ)

include P hH in
theorem syndrome_distribution :
    (∀ a b, 0 ≤ reading β H (syndrome X p a b)) ∧
      ∑ a, ∑ b, reading β H (syndrome X p a b) = 1 := by
  constructor
  · intro a b
    apply reading_nonneg H _ hH (P.syndrome_adjoint a b)
    rw [P.syndrome_product, if_pos ⟨rfl,rfl⟩]
  · simp only [reading, ← Finset.sum_div, ← trace_sum, ← Finset.sum_mul,
      P.syndrome_complete, Matrix.one_mul]
    exact div_self (gibbs_ne H hH β)

theorem marginal_electric (a : X.Col p) :
    ∑ b, reading β H (syndrome X p a b) = reading β H (electricOutcome X p a) := by
  simp only [reading, ← Finset.sum_div, ← trace_sum, ← Finset.sum_mul, syndrome,
    ← Finset.mul_sum, magnetic_complete, Matrix.mul_one]

include P in
theorem marginal_magnetic (b : X.Col (p+1+1)) :
    ∑ a, reading β H (syndrome X p a b) = reading β H (magneticOutcome X p b) := by
  simp only [reading, ← Finset.sum_div, ← trace_sum, ← Finset.sum_mul, syndrome,
    P.electric_complete, Matrix.one_mul]

end SpatialPair
end
end PolymerGas.Duality
