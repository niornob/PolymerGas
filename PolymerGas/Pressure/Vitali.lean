import PolymerGas.Pressure.RealSlice
import PolymerGas.Pressure.NormalFamily

namespace PolymerGas.Pressure
open Filter Topology Metric
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R r C : ℝ}

variable [ProperSpace E] {H : E → Prop}

theorem slice_vanishing (hs : RealSlice H) {F : ℕ → E → ℂ} (hr : r < R)
    (hd : ∀ n, DifferentiableOn ℂ (F n) (ball 0 R))
    (hb : ∀ n, ∀ x ∈ ball 0 R, ‖F n x‖ ≤ C)
    (hz : ∀ x ∈ ball 0 R, H x → Tendsto (fun n => F n x) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformlyOn (F ∘ φ) (fun _ => 0) atTop (closedBall 0 r) := by
  obtain ⟨t,hrt,ht⟩ := exists_between hr
  obtain ⟨g,φ,hφ,hu,hg⟩ := normal_family ht hd hb
  have he (x : E) (hx : x ∈ ball 0 t) (h : H x) : g x = 0 :=
    tendsto_nhds_unique (hu.tendsto_at (ball_subset_closedBall hx))
      ((hz x (ball_subset_ball ht.le hx) h).comp hφ.tendsto_atTop)
  refine ⟨φ,hφ,Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
  intro x hx
  have hx' := closedBall_subset_ball hrt hx
  rw [← slice_identity hs hg he x hx']
  exact hn x (ball_subset_closedBall hx')

/-- Uniformity in an arbitrary additional index is preserved even though on the
real slice the spatial threshold can depend on the individual source. -/
theorem slice_cauchy {I : Type} {s : Set I} {P : ℕ → I → E → ℂ}
    (hs : RealSlice H) (hr : r < R)
    (hp : ∀ᶠ i in atTop, ∀ M ∈ s, DifferentiableOn ℂ (P i M) (ball 0 R) ∧
      ∀ x ∈ ball 0 R, ‖P i M x‖ ≤ C)
    (hu : ∀ x ∈ ball 0 R, H x → UniformCauchySeqOn (fun i M => P i M x) atTop s) :
    UniformCauchySeqOn (fun i (p : I × E) => P i p.1 p.2) atTop (s ×ˢ closedBall 0 r) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 hp
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  by_contra hn
  push Not at hn
  choose i hi j hj p hmem he using fun n => hn (max k n)
  let F (n : ℕ) (x : E) := P (i n) (p n).1 x - P (j n) (p n).1 x
  have h₁ (n : ℕ) := hk (i n) (le_trans (le_max_left _ _) (hi n)) (p n).1 (hmem n).1
  have h₂ (n : ℕ) := hk (j n) (le_trans (le_max_left _ _) (hj n)) (p n).1 (hmem n).1
  have hd (n : ℕ) : DifferentiableOn ℂ (F n) (ball 0 R) := (h₁ n).1.sub (h₂ n).1
  have hb (n : ℕ) (x : E) (hx : x ∈ ball 0 R) : ‖F n x‖ ≤ C + C :=
    (norm_sub_le _ _).trans (add_le_add ((h₁ n).2 x hx) ((h₂ n).2 x hx))
  have hz (x : E) (hx : x ∈ ball 0 R) (h : H x) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨l,hl⟩ := Metric.uniformCauchySeqOn_iff.mp (hu x hx h) δ hδ
    refine ⟨l,fun n hnl => ?_⟩
    have h' := hnl.trans (le_max_right k n)
    rw [dist_zero_right]
    simpa only [F,dist_eq_norm_sub] using hl _ (h'.trans (hi n)) _ (h'.trans (hj n)) _ (hmem n).1
  obtain ⟨φ,_,hφ⟩ := slice_vanishing hs hr hd hb hz
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hφ ε hε).exists
  have hl := hn (p (φ n)).2 (hmem (φ n)).2
  apply (he (φ n)).not_gt
  simpa only [Function.comp_apply,F,dist_eq_norm_sub,zero_sub,norm_neg] using hl

end
end PolymerGas.Pressure
