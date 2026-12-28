import PolymerGas.Pressure.Interior
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

namespace PolymerGas.Pressure
open Filter Topology Metric
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R r C : ℝ}

open BoundedContinuousFunction

theorem normal_family [ProperSpace E] {F : ℕ → E → ℂ} (hr : r < R)
    (hd : ∀ n, DifferentiableOn ℂ (F n) (ball 0 R))
    (hb : ∀ n, ∀ x ∈ ball 0 R, ‖F n x‖ ≤ C) :
    ∃ (g : E → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformlyOn (F ∘ φ) g atTop (closedBall 0 r) ∧
      DifferentiableOn ℂ g (ball 0 r) := by
  let K := closedBall (0 : E) r
  let A (n : ℕ) : K →ᵇ ℂ := mkOfCompact
    ⟨fun x => F n x,continuousOn_iff_continuous_restrict.mp
      ((hd n).continuousOn.mono (closedBall_subset_ball hr))⟩
  have hc : IsCompact (closure (Set.range A)) := by
    apply arzela_ascoli (closedBall 0 C) (isCompact_closedBall _ _)
    · rintro _ x ⟨n,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      exact hb n x (closedBall_subset_ball hr x.property)
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hc : Continuous (fun y : K => 2*C/(R-r) * dist x y) := by fun_prop
    have hl := hc.continuousAt (x := x) |>.eventually (gt_mem_nhds
      (show 2*C/(R-r) * dist x x < ε by simpa using hε))
    filter_upwards [hl] with y hy
    rintro ⟨_,n,rfl⟩
    exact (interior_lipschitz hr (hd n) (hb n) x.property y.property).trans_lt hy
  obtain ⟨f,_,φ,hφ,hf⟩ := hc.tendsto_subseq (fun n => subset_closure (Set.mem_range_self (f := A) n))
  let g (x : E) := if h : x ∈ K then f ⟨x,h⟩ else 0
  have hu : TendstoUniformlyOn (F ∘ φ) g atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with n hn
    intro x hx
    rw [dist_comm,show g x = f ⟨x,hx⟩ from dif_pos hx]
    exact (dist_coe_le_dist (⟨x,hx⟩ : K)).trans_lt hn
  exact ⟨g,φ,hφ,hu,interior_limit (fun n => (hd (φ n)).mono (ball_subset_ball hr.le))
    (hu.mono ball_subset_closedBall)⟩

end
end PolymerGas.Pressure
