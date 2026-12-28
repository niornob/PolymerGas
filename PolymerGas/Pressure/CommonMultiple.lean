import PolymerGas.Pressure.JointLimits

/-! Two positive sides have a common multiple. Estimating each system against
that larger torus avoids comparing two unrelated boundary strips. -/

namespace PolymerGas.Pressure
open Filter Topology
noncomputable section

variable {E : Type} [MetricSpace E] {P : ℕ → ℕ → E} {Q : ℕ → E} {m : ℕ}

theorem common_multiple_cauchy {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, ∀ k : ℕ, 0 < k → i ∣ k → ∀ M ≥ m, dist (P i M) (P k M) ≤ err i) :
    UniformCauchySeqOn P atTop (Set.Ici m) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((eventually_gt_atTop 0).and (h.and (he.eventually (gt_mem_nhds (half_pos hε)))))
  refine ⟨n,fun i hi j hj M hM => ?_⟩
  obtain ⟨hi,hi',he₁⟩ := hn i hi
  obtain ⟨hj,hj',he₂⟩ := hn j hj
  have hp := Nat.mul_pos hi hj
  have hu := (hi' _ hp (dvd_mul_right i j) M hM).trans_lt he₁
  have hv := (hj' _ hp (dvd_mul_left j i) M hM).trans_lt he₂
  exact (dist_triangle_right _ _ (P (i*j) M)).trans_lt
    ((add_lt_add hu hv).trans_eq (add_halves ε))

theorem common_multiple_limits [CompleteSpace E] [Nonempty E]
    {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, ∀ k : ℕ, 0 < k → i ∣ k → ∀ M ≥ m, dist (P i M) (P k M) ≤ err i)
    (hq : ∀ᶠ i in atTop, Tendsto (P i) atTop (𝓝 (Q i))) :
    ∃ z : E, ∃ W : ℕ → E, Tendsto (fun t : ℕ × ℕ => P t.1 t.2) atTop (𝓝 z) ∧
      Tendsto Q atTop (𝓝 z) ∧ TendstoUniformlyOn P W atTop (Set.Ici m) ∧
      Tendsto W atTop (𝓝 z) :=
  joint_limits (common_multiple_cauchy he h) hq

end
end PolymerGas.Pressure
