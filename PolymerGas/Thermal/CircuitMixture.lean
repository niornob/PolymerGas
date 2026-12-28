import PolymerGas.Thermal.IdleCircuit

namespace PolymerGas.Thermal
open Matrix Quantum
open scoped Classical Kronecker
noncomputable section

open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {R : Finset I → Finset I} {ρ : Op N I}

/-- The convex hull permits shared randomness, including different
unitaries, ancillas and product inputs in the same mixture. -/
def circuitMixtures (N : ℕ) [NeZero N] (R : Finset I → Finset I) : Set (Op N I) :=
  convexHull ℝ {ρ | Prepared R ρ}

theorem prepared_mem (h : Prepared R ρ) : ρ ∈ circuitMixtures N R :=
  subset_convexHull ℝ _ h

theorem mixtures_nonempty (hr : ∀ S, S ⊆ R S) : (circuitMixtures N R).Nonempty := by
  obtain ⟨ρ,hρ⟩ := prepared_exists (N := N) hr
  exact ⟨ρ,prepared_mem hρ⟩

theorem mixture_density (h : ρ ∈ circuitMixtures N R) : Density ρ := by
  have hc : Convex ℝ {σ : Op N I | Density σ} := by
    intro σ hσ τ hτ a b ha hb hab
    change Density σ at hσ
    change Density τ at hτ
    refine ⟨(hσ.1.smul ha).add (hτ.1.smul hb),?_⟩
    rw [trace_add,trace_smul,trace_smul,hσ.2,hτ.2,← add_smul,hab,one_smul]
  exact convexHull_min (fun _ hs => hs.1) hc h

theorem mixture_expectation (Q : Op N I) {c : ℝ}
    (h : ∀ σ, Prepared R σ → (trace (Q * σ)).re ≤ c)
    (hρ : ρ ∈ circuitMixtures N R) : (trace (Q * ρ)).re ≤ c := by
  have hc : Convex ℝ {σ : Op N I | (trace (Q * σ)).re ≤ c} := by
    intro σ hσ τ hτ a b ha hb hab
    change (trace (Q * σ)).re ≤ c at hσ
    change (trace (Q * τ)).re ≤ c at hτ
    change (trace (Q * (a • σ + b • τ))).re ≤ c
    rw [mul_add,mul_smul_comm,mul_smul_comm,trace_add,trace_smul,trace_smul,
      Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hσ ha)
      (mul_le_mul_of_nonneg_left hτ hb)).trans_eq (by rw [← add_mul,hab,one_mul])
  exact convexHull_min (fun σ hs => h σ hs) hc hρ

end
end PolymerGas.Thermal
