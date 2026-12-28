import PolymerGas.Thermal.CircuitDistance
import PolymerGas.Thermal.MixtureTest

namespace PolymerGas.Thermal
open Matrix Cubical Activity Gas Spacetime
open scoped Classical Kronecker
noncomputable section

open Quantum Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {R : Finset I → Finset I} {Q ρ : Op N I}

theorem distance_close (hr : ∀ S, S ⊆ R S) (hρ : Density ρ)
    (hq : Qᴴ = Q) (hi : Q * Q = Q) {a δ : ℝ} (hd : 0 < δ) (he : a < δ/2)
    (ha : 1 - a ≤ (trace (Q * ρ)).re)
    (hb : ∀ σ ∈ circuitMixtures N R, (trace (Q * σ)).re ≤ δ/2) :
    |circuitDistance R ρ - 1| < δ := by
  obtain ⟨hl,hu⟩ := distance_sandwich hr hρ hq hi ha hb
  rw [abs_lt]
  constructor <;> linarith

variable {D k q : ℕ} (h : (k : ℤ)+1+1+(q+1)+1 = D)

/-- A single threshold in the volume suffices for all states with
the required test mass, regardless of the preparation parameters. -/
theorem test_distance (hN : 2 ≤ N) (K : ℝ) {c : ℝ} (hc : 0 < c) (r : ℕ → ℕ)
    (hr : Tendsto (fun L : ℕ => (r L:ℝ)/L) atTop (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (ρ : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))), Density ρ →
      1 - K/L ≤ probability (torus (ZMod N) D L) (k+1) (goodEvent h (logCut D c L)) ρ →
      |circuitDistance (I := (torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))
        (tube (r L)) ρ - 1| < δ := by
  have he := (tendsto_const_nhds (x := K)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd' := half_pos hd
  filter_upwards [mixtures_eventually h hN hc r hr hd',he.eventually (gt_mem_nhds hd')]
    with L hm hl
  intro _ ρ hρ ha
  obtain ⟨hq,hi⟩ := good_projector (N := N) (L := L) h (logCut D c L)
  exact distance_close (I := (torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))
    (R := tube (r L)) (fun S => tube_contains S _) hρ hq hi hd hl ha hm

end
end PolymerGas.Thermal
