import PolymerGas.Thermal.CoverTuples

namespace PolymerGas.Thermal
open Cubical Activity Gas Spacetime
open scoped Classical
noncomputable section

open Quantum Pressure Filter

variable {N D k q : ℕ} [NeZero N]

/-- Purity of the 8L-block comparison state, including the error uniform in
the block width and step size. -/
theorem comparison_purity (h : (k : ℤ)+1+1+(q+1)+1 = D) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (u : HermitianData (torus (ZMod N) D L) (k+1)) (ε Jmin β s : ℝ),
      Extended N D (k+2) ε Jmin β s →
      (∀ a, Jmin ≤ (u.J a).re) → (∀ a, Jmin ≤ (u.K a).re) →
      (∀ c, ∑ j, ‖u.f c j‖ ≤ s) → (∀ c, ∑ j, ‖u.g c j‖ ≤ s) →
      ∀ (a : ℕ) [NeZero a] (t : ℝ), duration ε Jmin/2 ≤ a*t ∧ a*t ≤ 2*duration ε Jmin →
      let y := (Matrix.trace (stepState u t (8*L*a) ^ 2)).re
      1 ≤ 2 * degeneracy N D k * y ∧
        |degeneracy N D k * y - 1| ≤ 6 * coverError D L := by
  filter_upwards [cover_small D] with L hl
  intro _ u ε Jmin β s hr hJ hK hf hg a _ t hw
  dsimp only [stepState]
  rw [purity_trace (step_psd (Point.gridPair N D L (k+1) (q+1) (by omega)) u t)]
  exact double_purity h u t hr hJ hK hf hg hl.1 hl.2 a hw (circle_lifts h u t a)

/-- The component estimate of Theorem 4.4(i). The large-volume cutoff
precedes all temperatures, couplings, sources, event thresholds and meshes. -/
theorem uniform_component_tail (h : (k : ℤ)+1+1+(q+1)+1 = D) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
      (u : HermitianData (torus (ZMod N) D L) (k+1)) (ε Jmin β s : ℝ),
      Extended N D (k+2) ε Jmin β s →
      (∀ a, Jmin ≤ (u.J a).re) → (∀ a, Jmin ≤ (u.K a).re) →
      (∀ c, ∑ j, ‖u.f c j‖ ≤ s) → (∀ c, ∑ j, ‖u.g c j‖ ≤ s) →
      ∀ r : ℕ, 0 < r →
      let prob := probability (torus (ZMod N) D L) (k+1) (componentEvent h r)
      let C := 2 * degeneracy N D k * decayFactor D (N*ε)
      let c := decayRate D (N*ε)
      let bound := C * (L:ℝ)^(D+1) * Real.exp (-c*r)
      0 < C ∧ 0 < c ∧
      prob (gibbsState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β) ≤ bound ∧
      ∀ M : ℕ, ⌊β/duration ε Jmin⌋₊ ≤ M →
        prob (symState (torus (ZMod N) D L) (k+1) u.J u.K u.g u.f β M) ≤ bound := by
  filter_upwards [short_cutoff D,cover_small D] with L hl hc
  intro _ u ε Jmin β s hr hJ hK hf hg r hr'
  obtain ⟨hC,hc',he⟩ := long_constants N D k (by omega) hr.small.1 hr.small.2
  have ht := lifts_in_range h u (duration ε Jmin)
  refine ⟨hC,hc',?_,?_⟩
  · exact (quantum_tail h u hr hJ hK hf hg hc.1 hc.2 hl ht r hr').trans_eq (he L r)
  · exact fun M hM => (mesh_tail h u hr hJ hK hf hg hc.1 hc.2 hl ht r hr' M hM).trans_eq (he L r)

end
end PolymerGas.Thermal
