import PolymerGas.Thermal.Separation
import PolymerGas.Thermal.Defects

namespace PolymerGas.Thermal
open Matrix Cubical Activity Gas Spacetime
open scoped Classical Kronecker
noncomputable section

open Pressure Quantum Filter Topology
variable {N D k q : ℕ} [NeZero N] (h : (k : ℤ)+1+1+(q+1)+1 = D)

/-- Theorem 4.4. For any tolerance and sublinear circuit range, one
volume cutoff works throughout the admissible region. Only the upper
bound on the negative log per sheet area involves the fixed temperature. -/
theorem thermal_order (hN : 2 ≤ N) {ε : ℝ} (he : 0 < N * ε)
    (ht : N * ε ≤ threshold D) (r : ℕ → ℕ)
    (hr : Tendsto (fun L : ℕ => (r L:ℝ)/L) atTop (𝓝 0)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (u : HermitianData (torus (ZMod N) D L) (k+1)) (J C β s : ℝ),
      Extended N D (k+2) ε J β s → J ≤ C →
      (∀ a, J ≤ (u.J a).re ∧ (u.J a).re ≤ C) →
      (∀ c, J ≤ (u.K c).re ∧ (u.K c).re ≤ C) →
      (∀ b, ∑ j, (‖u.g b j‖ + ‖u.f b j‖) ≤ s) →
      let K := 2 * degeneracy N D k * decayFactor D (N*ε)
      let c := decayRate D (N*ε)
      let b := sheetRate N D k q β C (2 * duration ε J)⁻¹
      let d := circuitDistance (N := N) (I := (torus (ZMod N) D L).cell (((k+1:ℕ):ℤ)+1))
        (tube (r L))
      let conclusion := fun ρ => DefectBounds h K c b ρ ∧ |d ρ - 1| < δ
      0 < K ∧ 0 < c ∧ 0 < b ∧
      conclusion (gibbsState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β) ∧
      ∀ M : ℕ, ⌊β/duration ε J⌋₊ ≤ M →
        conclusion (symState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β M) := by
  filter_upwards [thermal_defects h hN he ht,thermal_separation h hN he ht r hr hd]
    with L hdef hsep
  intro _ u J C β s hu hJC hJ hK hsrc
  obtain ⟨h1,h2,h3,hG,hM⟩ := hdef u J C β s hu hJC hJ hK hsrc
  obtain ⟨hg,hm⟩ := hsep u J β s hu (fun a => (hJ a).1) (fun a => (hK a).1)
    (fun a => (source_components (hsrc a)).1) (fun a => (source_components (hsrc a)).2.1)
  exact ⟨h1,h2,h3,⟨hG,hg⟩,fun M hM' => ⟨hM M hM',hm M hM'⟩⟩

end
end PolymerGas.Thermal
