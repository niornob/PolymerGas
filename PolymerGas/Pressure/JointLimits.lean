import PolymerGas.Pressure.SpatialCauchy
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith

/-! A spatial estimate uniform in all allowed meshes permits arbitrary relative rates. -/

namespace PolymerGas.Pressure
open Filter Topology
noncomputable section

variable {E : Type} [MetricSpace E] {P : ℕ → ℕ → E} {Q : ℕ → E} {m : ℕ}

theorem joint_of_spatial {z : E} (hu : UniformCauchySeqOn P atTop (Set.Ici m))
    (hq : ∀ᶠ i in atTop, Tendsto (P i) atTop (𝓝 (Q i)))
    (hz : Tendsto Q atTop (𝓝 z)) :
    Tendsto (fun t : ℕ × ℕ => P t.1 t.2) atTop (𝓝 z) := by
  rw [Metric.uniformCauchySeqOn_iff] at hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨n,hn⟩ := hu (ε/3) he
  obtain ⟨i,hi,hq',hiz⟩ := ((eventually_ge_atTop n).and
    (hq.and (Metric.tendsto_nhds.mp hz _ he))).exists
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp hq' _ he
  refine ⟨(n,max m k),fun t ht => ?_⟩
  have ht₂ : max m k ≤ t.2 := ht.2
  obtain ⟨hm,hk'⟩ := max_le_iff.mp ht₂
  have h₁ := hn t.1 ht.1 i hi t.2 hm
  have h₂ := hk t.2 hk'
  change dist (P t.1 t.2) z < ε
  exact (dist_triangle _ (P i t.2) _).trans_lt
    (by linarith [dist_triangle (P i t.2) (Q i) z])

theorem mesh_of_joint {z : E} {W : ℕ → E}
    (hj : Tendsto (fun t : ℕ × ℕ => P t.1 t.2) atTop (𝓝 z))
    (hw : ∀ M ≥ m, Tendsto (fun i => P i M) atTop (𝓝 (W M))) :
    Tendsto W atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop] at hj ⊢
  intro ε hε
  obtain ⟨t,ht⟩ := hj _ (half_pos hε)
  refine ⟨max m t.2,fun M hM => ?_⟩
  obtain ⟨hm,hM⟩ := max_le_iff.mp hM
  refine lt_of_le_of_lt (le_of_tendsto ((hw M hm).dist tendsto_const_nhds) ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop t.1] with i hi
  exact (ht (i,M) ⟨hi,hM⟩).le

theorem joint_limits [CompleteSpace E] [Nonempty E]
    (hu : UniformCauchySeqOn P atTop (Set.Ici m))
    (hq : ∀ᶠ i in atTop, Tendsto (P i) atTop (𝓝 (Q i))) :
    ∃ z : E, ∃ W : ℕ → E, Tendsto (fun t : ℕ × ℕ => P t.1 t.2) atTop (𝓝 z) ∧
      Tendsto Q atTop (𝓝 z) ∧ TendstoUniformlyOn P W atTop (Set.Ici m) ∧
      Tendsto W atTop (𝓝 z) := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (spatial_quantum_cauchy hu hq)
  have hj := joint_of_spatial hu hq hz
  let W M := limUnder atTop (fun i => P i M)
  have hw (M) (hM : m ≤ M) : Tendsto (fun i => P i M) atTop (𝓝 (W M)) := by
    obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (hu.cauchySeq (x := M) hM)
    unfold W
    rwa [hw.limUnder_eq]
  exact ⟨z,W,hj,hz,hu.tendstoUniformlyOn_of_tendsto hw,mesh_of_joint hj hw⟩

end
end PolymerGas.Pressure
