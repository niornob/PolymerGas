import PolymerGas.Thermal.LongTail

/-! The two-lift property is the remaining geometric input. The cutoff
for the analytic estimates precedes the quantifiers on temperature and mesh. -/

namespace PolymerGas.Thermal
open Cubical Activity Gas
open scoped Classical
noncomputable section
open Quantum Pressure Filter

variable {N D k q : ℕ} [NeZero N] {ε Jmin s : ℝ}

theorem tail_criterion (h : (k : ℤ)+1+1+(q+1)+1 = D) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (u : HermitianData (torus (ZMod N) D L) (k+1)) (β : ℝ),
      Extended N D (k+2) ε Jmin β s →
      (∀ a, Jmin ≤ (u.J a).re) → (∀ a, Jmin ≤ (u.K a).re) →
      (∀ c, ∑ j, ‖u.f c j‖ ≤ s) → (∀ c, ∑ j, ‖u.g c j‖ ≤ s) →
      LiftsInRange h u (duration ε Jmin) →
      ∀ r : ℕ, 0 < r →
      let prob := probability (torus (ZMod N) D L) (k+1) (componentEvent h r)
      let bound := longBound N D k L (N*ε) r
      prob (gibbsState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β) ≤ bound ∧
      ∀ M : ℕ, ⌊β/duration ε Jmin⌋₊ ≤ M →
        prob (symState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β M) ≤ bound := by
  filter_upwards [short_cutoff D,cover_small D] with L hl hc
  intro _ u β hr hJ hK hf hg hLift r hr'
  exact ⟨quantum_tail h u hr hJ hK hf hg hc.1 hc.2 hl hLift r hr',
    mesh_tail h u hr hJ hK hf hg hc.1 hc.2 hl hLift r hr'⟩

theorem long_constants (N D k : ℕ) [NeZero N] {b : ℝ}
    (hd : 0 < D) (hb : 0 < b) (ht : b ≤ threshold D) :
    0 < 2 * degeneracy N D k * decayFactor D b ∧ 0 < decayRate D b ∧
    ∀ L r, longBound N D k L b r =
      2 * degeneracy N D k * decayFactor D b * (L:ℝ)^(D+1) * Real.exp (-decayRate D b * r) := by
  obtain ⟨hp,hr⟩ := decay_positive hd hb ht
  have := degeneracy_ge N D k
  refine ⟨mul_pos (by linarith) hp,hr,fun L r => ?_⟩
  unfold longBound shortBound
  ring

end
end PolymerGas.Thermal
