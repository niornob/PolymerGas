import PolymerGas.Pressure.VolumeBounds

namespace PolymerGas.Pressure
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ) (β : ℝ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)

theorem fixed_volume {m L D : ℕ} [NeZero L] [NeZero m] {r R C : ℝ} (hr : 0 ≤ r) (hR : r < R)
    (P : ∀ M : ℕ, [NeZero M] → m ≤ M → Sources N (X.cell (p+1)) → ℂ)
    (ha : ∀ (M : ℕ) [NeZero M] (h : m ≤ M), DifferentiableOn ℂ (P M h) (Metric.ball 0 R))
    (h0 : ∀ (M : ℕ) [NeZero M] (h : m ≤ M), (P M h 0).im = 0)
    (hb : ∀ (M : ℕ) [NeZero M] (h : m ≤ M) (t : Sources N (X.cell (p+1))),
      (∀ i, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖shiftSource t i j‖ + ‖clockSource t i j‖) ≤ r) →
      Complex.exp ((L:ℂ)^D * P M h t) = trotterFamily X p β J K M t ∧ ‖P M h t‖ ≤ C) :
    QuantumPressure ((L:ℝ)^D) C r (quantumFamily X p β J K) (meshes m P) := by
  exact VolumeBounds.quantum X p β J K hr (volume_bounds X p β J K hr hR P ha h0 hb)

end
end PolymerGas.Pressure
