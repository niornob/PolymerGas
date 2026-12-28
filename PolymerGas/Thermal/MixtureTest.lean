import PolymerGas.Thermal.CircuitMixture
import PolymerGas.Thermal.CircuitTrace
import PolymerGas.Thermal.IndependentTest

namespace PolymerGas.Thermal
open Matrix Cubical Activity Gas Spacetime
open scoped Classical Kronecker
noncomputable section

open Quantum Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I] {N b : ℕ} [NeZero N]
    {R : Finset I → Finset I} {Q ρ : Op N I}

theorem mixture_test (hρ : ρ ∈ circuitMixtures N R) (hq : Qᴴ = Q) (hi : Q * Q = Q)
    (hp : HasReadings (b+1) R Q) : (trace (Q * ρ)).re ≤ outcomeCap N ^ b :=
  mixture_expectation Q (fun _ h => test_upper h.1 hq hi hp (circuit_independent h _)) hρ

theorem mixture_of_independent {δ : ℝ} (n : ℕ)
    (ht : ∀ τ : Op N I, Density τ → IndependentOutcomes n R τ → (trace (Q * τ)).re < δ) :
    ∀ τ ∈ circuitMixtures N R, (trace (Q * τ)).re ≤ δ :=
  fun _ hτ => mixture_expectation Q (fun _ h => (ht _ h.1 (circuit_independent h n)).le) hτ

variable {D k q : ℕ} (h : (k : ℤ)+1+1+(q+1)+1 = D)

/-- The choice of the less predictable family is made separately for
each circuit. The good projector itself does not depend on the mixture. -/
theorem mixtures_eventually (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) (r : ℕ → ℕ)
    (hr : Tendsto (fun L : ℕ => (r L:ℝ)/L) atTop (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (σ : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))),
      σ ∈ circuitMixtures (I := (torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1)) N (tube (r L)) →
      probability (torus (ZMod N) D L) (k+1) (goodEvent h (logCut D c L)) σ ≤ δ := by
  obtain ⟨n,_,hn⟩ := independent_test h hN hc r hr hd
  filter_upwards [hn] with L hl
  intro _
  exact mixture_of_independent (I := (torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))
    (N := N) (R := tube (r L))
    (Q := event (torus (ZMod N) D L) (k+1) (goodEvent h (logCut D c L))) n hl

end
end PolymerGas.Thermal
