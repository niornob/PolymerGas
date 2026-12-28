import PolymerGas.Thermal.Retained
import PolymerGas.Thermal.ConstantModes

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] (e : I ≃ A × B)
open Quantum
variable {N : ℕ} [NeZero N]

theorem retained_average {M : Matrix I I ℂ} (h : Retained e M) :
    Retained e (average N M) :=
  retained_smul _ (retained_sum fun j => retained_pow h j.val)

theorem retained_hamiltonian {S J : Type} [Fintype S] [Fintype J]
    (F : S → Matrix I I ℂ) (W : J → Matrix I I ℂ) (K : S → ℂ)
    (U : Finset J) (g : J → ZMod N → ℂ)
    (hf : ∀ a, K a ≠ 0 → Retained e (F a))
    (hw : ∀ j, j ∉ U → Retained e (W j)) :
    Retained e (hamiltonian F W K (retainMode U g)) := by
  apply retained_sub
  · apply retained_neg
    apply retained_sum
    intro a
    by_cases h : K a = 0
    · rw [h,zero_smul]; exact retained_zero e
    exact retained_smul _ (retained_average e (hf a h))
  · apply retained_sum
    intro b
    apply retained_sum
    intro j
    by_cases hj : j = 0
    · rw [hj,ZMod.val_zero,pow_zero]
      exact retained_smul _ (retained_one e)
    by_cases hb : b ∈ U
    · rw [retainMode,if_pos ⟨hb,hj⟩,zero_smul]
      exact retained_zero e
    exact retained_smul _ (retained_pow (hw b hb) _)

end
end PolymerGas.Thermal
