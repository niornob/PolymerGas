import PolymerGas.Thermal.Events
import PolymerGas.Thermal.Density

namespace PolymerGas.Thermal
open Matrix NormedSpace Quantum Duality Pressure Filter Topology
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s) (u : HermitianData X p) {β : ℝ} (hb : 0 ≤ β)

variable (E : Set (X.Col p × X.Col (p+1+1)))

def probability (X : Cellular (ZMod N)) (p : ℕ) (E : Set (X.Col p × X.Col (p+1+1)))
    (ρ : Op N (X.cell (p+1))) := (trace (event X p E * ρ)).re

include P

theorem event_compl : event X p E + event X p Eᶜ = 1 := by
  rw [← P.syndrome_complete,event,event,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : (a,b) ∈ E <;> simp [h]

theorem event_nonneg {ρ : Op N (X.cell (p+1))} (h : Density ρ) :
    0 ≤ trace (event X p E * ρ) := by
  have ht := (h.1.mul_mul_conjTranspose_same (event X p E)).trace_nonneg
  rw [event_adjoint P,trace_mul_cycle,event_mul P,Set.inter_self] at ht
  exact ht

theorem probability_bounds {ρ : Op N (X.cell (p+1))} (h : Density ρ) :
    0 ≤ probability X p E ρ ∧ probability X p E ρ ≤ 1 := by
  have ht := congrArg (fun A => trace (A * ρ)) (event_compl P E)
  simp only [add_mul,trace_add,one_mul,h.2] at ht
  have hh := congrArg Complex.re ht
  rw [Complex.add_re,Complex.one_re] at hh
  exact ⟨(Complex.nonneg_iff.mp (event_nonneg P E h)).1,
    (le_add_of_nonneg_right (Complex.nonneg_iff.mp (event_nonneg P Eᶜ h)).1).trans_eq hh⟩

include hb in
theorem probability_limit :
    Tendsto (fun M => probability X p E (symState X p u.J u.K u.g u.f β M))
      atTop (𝓝 (probability X p E (gibbsState X p u.J u.K u.g u.f β))) := by
  have hc : Continuous (probability X p E) :=
    Complex.continuous_re.comp ((continuous_const.mul continuous_id).matrix_trace)
  exact (hc.tendsto _).comp (state_limit P u hb)

end
end PolymerGas.Thermal
