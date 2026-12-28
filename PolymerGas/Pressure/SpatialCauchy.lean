import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform spatial Cauchy estimates on the allowed meshes pass to the quantum limit. -/

namespace PolymerGas.Pressure
open Filter Topology
noncomputable section

variable {E : Type} [MetricSpace E] {P : ℕ → ℕ → E} {Q : ℕ → E} {m : ℕ}

theorem spatial_cauchy_of_boxes
    (hb : ∀ ε : ℝ, 0 < ε → ∃ b : ℕ → E, ∀ᶠ i in atTop, ∀ M ≥ m, dist (P i M) (b M) < ε) :
    UniformCauchySeqOn P atTop (Set.Ici m) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨b,hb⟩ := hb (ε/2) (half_pos hε)
  obtain ⟨n,hn⟩ := eventually_atTop.1 hb
  refine ⟨n,fun i hi j hj M hM => (dist_triangle_right _ _ (b M)).trans_lt ?_⟩
  exact (add_lt_add (hn i hi M hM) (hn j hj M hM)).trans_eq (add_halves ε)

theorem spatial_quantum_cauchy (hu : UniformCauchySeqOn P atTop (Set.Ici m))
    (hq : ∀ᶠ i in atTop, Tendsto (P i) atTop (𝓝 (Q i))) : CauchySeq Q := by
  rw [Metric.uniformCauchySeqOn_iff] at hu
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := hu (ε/2) (half_pos hε)
  obtain ⟨k,hk⟩ := eventually_atTop.1 hq
  refine ⟨max n k,fun i hi j hj => ?_⟩
  obtain ⟨hi,hik⟩ := max_le_iff.mp hi
  obtain ⟨hj,hjk⟩ := max_le_iff.mp hj
  refine lt_of_le_of_lt (le_of_tendsto ((hk i hik).dist (hk j hjk)) ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop m] with M hM
  exact (hn i hi j hj M hM).le

end
end PolymerGas.Pressure
