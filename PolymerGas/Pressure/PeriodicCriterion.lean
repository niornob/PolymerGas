import PolymerGas.Pressure.JointLimits
import PolymerGas.Pressure.CutVolume

/-! Apply the uniform spatial criterion along any sequence of allowed sides,
in particular all multiples of a prescribed period. -/

namespace PolymerGas.Pressure
open Filter Topology
noncomputable section

variable {E : Type} [MetricSpace E] {P : ℕ → ℕ → E} {Q : ℕ → E} {m : ℕ}

theorem cut_rate_small {side : ℕ → ℕ} (ht : Tendsto side atTop atTop)
    (d : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in atTop, C * cutRate d (side i) (side j) < ε := by
  have hs : Tendsto (fun i => (side i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have h₁ : Tendsto (fun j => C * (d * (2/(side j : ℝ)))) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (2:ℝ))).div_atTop hs).const_mul (d:ℝ)).const_mul C
  filter_upwards [h₁.eventually (gt_mem_nhds hε)] with j hj
  have h₂ : Tendsto (fun i => C * cutRate d (side i) (side j)) atTop
      (𝓝 (C * (d * (2/(side j : ℝ))))) := by
    have hu := (tendsto_const_nhds (x := (side j : ℝ))).div_atTop hs
    simpa [cutRate] using
      (((tendsto_const_nhds (x := 2/(side j : ℝ))).add hu).const_mul (d:ℝ)).const_mul C
  exact h₂.eventually (gt_mem_nhds hj)

theorem periodic_limits [CompleteSpace E] [Nonempty E]
    {side : ℕ → ℕ} (ht : Tendsto side atTop atTop) {d : ℕ} {C : ℝ}
    (hb : ∀ᶠ j in atTop, ∃ b : ℕ → E, ∀ᶠ i in atTop, ∀ M ≥ m,
      dist (P i M) (b M) ≤ C * cutRate d (side i) (side j))
    (hq : ∀ᶠ i in atTop, Tendsto (P i) atTop (𝓝 (Q i))) :
    ∃ z : E, ∃ W : ℕ → E, Tendsto (fun t : ℕ × ℕ => P t.1 t.2) atTop (𝓝 z) ∧
      Tendsto Q atTop (𝓝 z) ∧ TendstoUniformlyOn P W atTop (Set.Ici m) ∧
      Tendsto W atTop (𝓝 z) := by
  refine joint_limits (m := m) (spatial_cauchy_of_boxes ?_) hq
  intro ε hε
  obtain ⟨j,⟨b,hb⟩,hj⟩ := (hb.and (cut_rate_small ht d C hε)).exists
  exact ⟨b,(hb.and hj).mono fun _ h M hM => (h.1 M hM).trans_lt h.2⟩

end
end PolymerGas.Pressure
