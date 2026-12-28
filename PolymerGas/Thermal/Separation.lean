import PolymerGas.Thermal.TestDistance
import PolymerGas.Thermal.ThermalTest

namespace PolymerGas.Thermal
open Matrix Cubical Activity Gas Spacetime
open scoped Classical Kronecker
noncomputable section

open Pressure Quantum Filter Topology
variable {N D k q : ℕ} [NeZero N] (h : (k : ℤ)+1+1+(q+1)+1 = D)

include h in
/-- Theorem 4.4(ii), in the uniform epsilon formulation of convergence.
The volume cutoff precedes the temperature, couplings, sources and mesh. -/
theorem thermal_separation (hN : 2 ≤ N) {ε : ℝ} (he : 0 < N * ε)
    (ht : N * ε ≤ threshold D) (r : ℕ → ℕ)
    (hr : Tendsto (fun L : ℕ => (r L:ℝ)/L) atTop (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (u : HermitianData (torus (ZMod N) D L) (k+1)) (J β s : ℝ),
      Extended N D (k+2) ε J β s →
      (∀ a, J ≤ (u.J a).re) → (∀ a, J ≤ (u.K a).re) →
      (∀ b, ∑ j, ‖u.f b j‖ ≤ s) → (∀ b, ∑ j, ‖u.g b j‖ ≤ s) →
      let d := circuitDistance (N := N) (I := (torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))
        (tube (r L))
      |d (gibbsState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β) - 1| < δ ∧
      ∀ M : ℕ, ⌊β/duration ε J⌋₊ ≤ M →
        |d (symState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β M) - 1| < δ := by
  let K := 2 * degeneracy N D k * decayFactor D (N*ε)
  obtain ⟨_,hc,_⟩ := long_constants N D k (by omega) he ht
  filter_upwards [uniform_good_test h he ht,test_distance h hN K hc r hr hd] with L hg hl
  intro _ u J β s hu hj hk hf hgs
  obtain ⟨h1,h2⟩ := hg.2 u J β s hu hj hk hf hgs
  let P := Point.gridPair N D L (k+1) (q+1) (by omega)
  have hb := (hu.duration_pos.trans_le hu.cold).le
  refine ⟨hl _ (gibbs_density P u hb) h1,?_⟩
  intro M hm
  haveI : NeZero M := ⟨((blocks_pos hu.duration_pos hu.cold).trans_le hm).ne'⟩
  exact hl _ (sym_density P u hb M) (h2 M hm)

end
end PolymerGas.Thermal
