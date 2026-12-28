import PolymerGas.Thermal.Probability

namespace PolymerGas.Thermal

open Matrix Quantum Duality
open scoped Classical

noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}

theorem probability_complement (P : SpatialPair X Y p s)
    (E : Set (X.Col p × X.Col (p+1+1)))
    {ρ : Op N (X.cell (p+1))} (h : Density ρ) :
    probability X p Eᶜ ρ = 1 - probability X p E ρ := by
  have hc := congrArg (fun A => trace (A * ρ)) (event_compl P E)
  simp only [add_mul, trace_add, one_mul, h.2] at hc
  have hr := congrArg Complex.re hc
  rw [Complex.add_re, Complex.one_re] at hr
  change (trace (event X p Eᶜ * ρ)).re = 1 - (trace (event X p E * ρ)).re
  linarith

end
end PolymerGas.Thermal
