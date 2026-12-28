import PolymerGas.Pressure.WeylBound

/-! The sum of the coefficient changes pays for all deleted operators. -/

namespace PolymerGas.Pressure
open Matrix Quantum Duality
open scoped Classical Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι]

variable {I B : Type} [Fintype I] [Fintype B] [Nonempty ι] [DecidableEq ι]

def changeCost (J J' : I → ℂ) (g g' : B → ZMod N → ℂ) :=
  (∑ a, ‖J a - J' a‖) + ∑ b, ∑ n, ‖g b n - g' b n‖

theorem hamiltonian_change (U : I → Matrix ι ι ℂ) (L : B → Matrix ι ι ℂ)
    (hu : ∀ a, ‖U a‖ ≤ 1) (hl : ∀ b, ‖L b‖ ≤ 1)
    (J J' : I → ℂ) (g g' : B → ZMod N → ℂ) :
    ‖hamiltonian U L J g - hamiltonian U L J' g'‖ ≤ changeCost J J' g g' := by
  have he (a b c d : Matrix ι ι ℂ) : -a-b-(-c-d) = -((a-c)+(b-d)) := by abel
  rw [hamiltonian,hamiltonian,he,norm_neg,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,changeCost]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← sub_smul,norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (average_norm N (U a) (hu a))
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [← sub_smul,norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (hl b)))

end
end PolymerGas.Pressure
