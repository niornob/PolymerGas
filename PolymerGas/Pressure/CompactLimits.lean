import PolymerGas.Pressure.ComplexLimits
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

namespace PolymerGas.Pressure
open Filter Topology Metric
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R r C : ℝ}

variable {P : ℕ → ℕ → E → ℂ} {Q W : ℕ → E → ℂ} {Z : E → ℂ} {m : ℕ}

theorem ComplexLimits.compact [ProperSpace E] (h : ComplexLimits P Q W Z m R)
    {s : Set E} (hs : IsCompact s) (hsub : s ⊆ ball 0 R) : UniformJoint P Q W Z m s := by
  obtain ⟨t,ht,hs'⟩ := exists_lt_subset_ball hs.isClosed hsub
  have ha := hs'.trans ball_subset_closedBall
  have hu := h.joint t ht
  exact ⟨hu.joint.mono ha,hu.quantum.mono ha,
    hu.spatial.mono (fun _ hx => ⟨hx.1,ha hx.2⟩),hu.mesh.mono ha⟩

theorem ComplexLimits.rates (h : ComplexLimits P Q W Z m R)
    {i M : ℕ → ℕ} (hi : Tendsto i atTop atTop) (hm : Tendsto M atTop atTop) (hr : r < R) :
    TendstoUniformlyOn (fun n => P (i n) (M n)) Z atTop (closedBall 0 r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨t,ht⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp (h.joint r hr).joint ε hε)
  filter_upwards [hi.eventually (eventually_ge_atTop t.1),
    hm.eventually (eventually_ge_atTop t.2)] with n hn hn'
  exact ht (i n,M n) ⟨hn,hn'⟩

theorem ComplexLimits.bounds (h : ComplexLimits P Q W Z m R)
    (hp : ∀ᶠ i in atTop, ∀ M ≥ m, ∀ x ∈ ball 0 R, ‖P i M x‖ ≤ C)
    (x : E) (hx : x ∈ ball 0 R) :
    ‖Z x‖ ≤ C ∧ ∀ M ≥ m, ‖W M x‖ ≤ C := by
  obtain ⟨t,hxt,ht⟩ := exists_between (mem_ball.mp hx)
  have he : x ∈ closedBall 0 t := mem_closedBall.mpr hxt.le
  have hw (M) (hm : m ≤ M) : ‖W M x‖ ≤ C := by
    refine le_of_tendsto ((h.joint t ht).spatial.tendsto_at
      (x := (M,x)) ⟨hm,he⟩).norm ?_
    exact hp.mono fun _ hi => hi M hm x hx
  exact ⟨le_of_tendsto ((h.joint t ht).mesh.tendsto_at he).norm
    (eventually_atTop.2 ⟨m,hw⟩),hw⟩

end
end PolymerGas.Pressure
