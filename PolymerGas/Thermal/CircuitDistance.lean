import PolymerGas.Thermal.CircuitMixture
import PolymerGas.Thermal.TraceCeiling

namespace PolymerGas.Thermal
open Matrix Quantum
open scoped Classical Kronecker
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {R : Finset I → Finset I} {Q ρ : Op N I}

/-- Infimum over the circuit class, with the conventional factor 1/2. -/
def circuitDistance (R : Finset I → Finset I) (ρ : Op N I) : ℝ :=
  sInf ((fun σ => traceNorm (ρ - σ) / 2) '' circuitMixtures N R)

theorem distance_sandwich (hr : ∀ S, S ⊆ R S) (hρ : Density ρ)
    (hq : Qᴴ = Q) (hi : Q * Q = Q) {a b : ℝ}
    (ha : a ≤ (trace (Q * ρ)).re)
    (hb : ∀ σ ∈ circuitMixtures N R, (trace (Q * σ)).re ≤ b) :
    a - b ≤ circuitDistance R ρ ∧ circuitDistance R ρ ≤ 1 := by
  let V := (fun σ => traceNorm (ρ - σ) / 2) '' circuitMixtures N R
  have hl : ∀ x ∈ V, a - b ≤ x := by
    rintro _ ⟨σ,hσ,rfl⟩
    exact (sub_le_sub ha (hb σ hσ)).trans (trace_witness hρ (mixture_density hσ) hq hi)
  obtain ⟨σ,hσ⟩ := mixtures_nonempty (N := N) hr
  have hm : traceNorm (ρ - σ) / 2 ∈ V := ⟨σ,hσ,rfl⟩
  exact ⟨le_csInf ⟨_,hm⟩ hl,(csInf_le ⟨_,hl⟩ hm).trans (trace_ceiling hρ (mixture_density hσ))⟩

/-- Taking limits of mixtures cannot lower this infimum. -/
theorem distance_le_closure (R : Finset I → Finset I) (hρ : Density ρ)
    {τ : Op N I} (hτ : τ ∈ closure (circuitMixtures N R)) :
    circuitDistance R ρ ≤ traceNorm (ρ - τ) / 2 := by
  have hc : IsClosed {σ : Op N I | circuitDistance R ρ ≤ traceNorm (ρ - σ) / 2} :=
    isClosed_le continuous_const
      ((continuous_traceNorm.comp (continuous_const.sub continuous_id)).div_const _)
  refine closure_minimal ?_ hc hτ
  intro σ hσ
  have hl : BddBelow ((fun σ => traceNorm (ρ - σ) / 2) '' circuitMixtures N R) := by
    refine ⟨0,?_⟩
    rintro _ ⟨ξ,hξ,rfl⟩
    simpa using trace_witness hρ (mixture_density hξ) (Q := 0) (by simp) (by simp)
  exact csInf_le hl ⟨σ,hσ,rfl⟩

end
end PolymerGas.Thermal
