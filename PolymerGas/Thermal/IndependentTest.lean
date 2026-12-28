import PolymerGas.Thermal.ParallelReadings
import PolymerGas.Thermal.TestUpper

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Filter Topology
variable {N D k q : ℕ} [NeZero N] (h : (k : ℤ)+1+1+(q+1)+1 = D)

/-- Choose the number of readings before taking the volume limit.
Independence is a hypothesis here. It need only be checked for the
individual preparation, before any convex mixing. -/
theorem independent_test (hN : 2 ≤ N) {c : ℝ} (hc : 0 < c) (R : ℕ → ℕ)
    (hr : Tendsto (fun L : ℕ => (R L:ℝ)/L) atTop (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (ρ : Op N ((torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))),
      Density ρ → IndependentOutcomes
        (I := (torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1)) n (tube (R L)) ρ →
      probability (torus (ZMod N) D L) (k+1) (goodEvent h (logCut D c L)) ρ < δ := by
  have hn : 0 ≤ outcomeCap N := by unfold outcomeCap; positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hn (outcomeCap_lt hN)
  obtain ⟨b,hb⟩ := (ht.eventually (gt_mem_nhds hd)).exists
  refine ⟨b+1,Nat.succ_pos _,?_⟩
  filter_upwards [readings_eventually (N := N) h (b+1) hc R hr] with L hp
  intro _ ρ hρ hind
  obtain ⟨ha,hi⟩ := good_projector (L := L) (N := N) h (logCut D c L)
  refine lt_of_le_of_lt ?_ hb
  unfold probability
  convert test_upper (I := (torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))
    hρ ha hi hp hind using 3

end
end PolymerGas.Thermal
