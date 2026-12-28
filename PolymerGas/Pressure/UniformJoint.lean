import PolymerGas.Pressure.JointLimits
import Mathlib.Analysis.Complex.Basic

namespace PolymerGas.Pressure
open Filter Topology Metric
open scoped Classical
noncomputable section

variable {E : Type} {s : Set E} {P : ℕ → ℕ → E → ℂ}
  {Q W : ℕ → E → ℂ} {Z : E → ℂ} {m : ℕ}

/-- The uniform statements on one test set. The fixed-mesh spatial
convergence is simultaneous over all meshes at or above the cutoff. -/
structure UniformJoint (P : ℕ → ℕ → E → ℂ) (Q W : ℕ → E → ℂ)
    (Z : E → ℂ) (m : ℕ) (s : Set E) : Prop where
  joint : TendstoUniformlyOn (fun t : ℕ × ℕ => P t.1 t.2) Z atTop s
  quantum : TendstoUniformlyOn Q Z atTop s
  spatial : TendstoUniformlyOn (fun i (p : ℕ × E) => P i p.1 p.2)
    (fun p => W p.1 p.2) atTop (Set.Ici m ×ˢ s)
  mesh : TendstoUniformlyOn W Z atTop s

theorem uniform_joint
    (hc : UniformCauchySeqOn (fun i (p : ℕ × E) => P i p.1 p.2) atTop (Set.Ici m ×ˢ s))
    (hq : ∀ᶠ i in atTop, TendstoUniformlyOn (P i) (Q i) atTop s)
    (hz : ∀ x ∈ s, Tendsto (fun i => Q i x) atTop (𝓝 (Z x)))
    (hw : ∀ x ∈ s, ∀ M ≥ m, Tendsto (fun i => P i M x) atTop (𝓝 (W M x))) :
    UniformJoint P Q W Z m s := by
  have hs := hc.tendstoUniformlyOn_of_tendsto
    (f := fun p : ℕ × E => W p.1 p.2) (fun p h => hw p.2 h.2 p.1 h.1)
  have he (ε : ℝ) (hε : 0 < ε) :
      ∃ k, (∀ i ≥ k, ∀ M ≥ m, ∀ x ∈ s, dist (P i M x) (W M x) < ε) ∧
        ∀ i ≥ k, ∀ x ∈ s, dist (Z x) (Q i x) ≤ ε := by
    obtain ⟨k,hk⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.mp hs ε hε).and hq)
    obtain ⟨l,hl⟩ := Metric.uniformCauchySeqOn_iff.mp hc ε hε
    refine ⟨max k l,?_,?_⟩
    · intro i hi M hM x hx
      rw [dist_comm]
      exact (hk i (le_max_left _ _ |>.trans hi)).1 (M,x) ⟨hM,hx⟩
    intro i hi x hx
    refine le_of_tendsto ((hz x hx).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop (max k l)] with j hj
    have hlim n (hn : max k l ≤ n) := (hk n ((le_max_left _ _).trans hn)).2.tendsto_at hx
    refine le_of_tendsto ((hlim j hj).dist (hlim i hi)) ?_
    filter_upwards [eventually_ge_atTop m] with M hM
    exact (hl j ((le_max_right _ _).trans hj) i ((le_max_right _ _).trans hi)
      (M,x) ⟨hM,hx⟩).le
  have hmesh : TendstoUniformlyOn W Z atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hp : 0 < ε/4 := by positivity
    obtain ⟨k,hk,hz'⟩ := he _ hp
    obtain ⟨i,hi,hu⟩ := ((eventually_ge_atTop k).and hq).exists
    filter_upwards [eventually_ge_atTop m,Metric.tendstoUniformlyOn_iff.mp hu _ hp] with M hM h
    intro x hx
    linarith [hz' i hi x hx,h x hx,hk i hi M hM x hx,
      dist_triangle (Z x) (Q i x) (P i M x),dist_triangle (Z x) (P i M x) (W M x)]
  refine ⟨?_,?_,hs,hmesh⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨k,hk,_⟩ := he _ (half_pos hε)
    obtain ⟨l,hl⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hmesh _ (half_pos hε))
    refine eventually_atTop.2 ⟨(k,max m l),fun t ht x hx => ?_⟩
    obtain ⟨hm,hM⟩ := max_le_iff.mp (show max m l ≤ t.2 from ht.2)
    exact (dist_triangle_right _ _ (W t.2 x)).trans_lt
      ((add_lt_add (hl _ hM x hx) (hk _ ht.1 _ hm x hx)).trans_eq (add_halves ε))
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨k,_,hk⟩ := he _ (half_pos hε)
    exact eventually_atTop.2 ⟨k,fun i hi x hx => (hk i hi x hx).trans_lt (half_lt_self hε)⟩

end
end PolymerGas.Pressure
