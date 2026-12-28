import PolymerGas.Thermal.Probability

namespace PolymerGas.Thermal
open scoped Classical
noncomputable section

open Matrix Quantum Duality
open scoped ComplexOrder

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s) {E F : Set (X.Col p × X.Col (p+1+1))}

include P in
theorem probability_mono {ρ : Op N (X.cell (p+1))} (hρ : Density ρ)
    (h : E ⊆ F) : probability X p E ρ ≤ probability X p F ρ := by
  have he : event X p F = event X p E + event X p (F \ E) := by
    rw [event,event,event,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : (a,b) ∈ E
    · simp [ha,h ha]
    · simp [ha]
  rw [probability,probability,he,add_mul,trace_add,Complex.add_re]
  exact le_add_of_nonneg_right (probability_bounds P (F \ E) hρ).1

end
end PolymerGas.Thermal
