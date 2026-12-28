import PolymerGas.Pressure.BranchGap
import Mathlib.Topology.MetricSpace.Cauchy

/-! A uniform trace limit gives a uniform Cauchy estimate for the normalized branches.
The lower bound used in the comparison is only for a fixed volume. -/

namespace PolymerGas.Pressure
open Filter Topology
open scoped Classical
noncomputable section

variable {E : Type} [TopologicalSpace E] {U : Set E} {o : E} {v C : ℝ}

def MeshBound (U : Set E) (o : E) (v C : ℝ) (F P : E → ℂ) : Prop :=
  ContinuousOn P U ∧ (P o).im = 0 ∧
  ∀ s ∈ U, Complex.exp ((v:ℂ) * P s) = F s ∧ ‖P s‖ ≤ C

theorem MeshBound.lower {F P : E → ℂ} (h : MeshBound U o v C F P) (hv : 1 ≤ v) :
    ∀ s ∈ U, Real.exp (-(v*C)) ≤ ‖F s‖ := by
  intro s hs
  rw [← (h.2.2 s hs).1,Complex.norm_exp,Real.exp_le_exp]
  have hn := mul_le_mul_of_nonneg_left (h.2.2 s hs).2 (zero_le_one.trans hv)
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact (neg_le_neg hn).trans (by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le (Complex.abs_re_le_norm _))
      (zero_le_one.trans hv))

theorem mesh_gap {F G P Q : E → ℂ}
    (hu : IsPreconnected U) (ho : o ∈ U) (hv : 1 ≤ v)
    (hp : MeshBound U o v C F P) (hq : MeshBound U o v C G Q)
    (hs : ∀ s ∈ U, dist (F s) (G s) ≤ Real.exp (-(v*C))/2) :
    ∀ s ∈ U, dist (P s) (Q s) ≤ 2 * (dist (F s) (G s) / Real.exp (-(v*C))) := by
  have hc := log_gap (Real.exp_pos (-(v*C))) hu ho
    ((continuousOn_const (c := (v:ℂ))).mul hp.1) ((continuousOn_const (c := (v:ℂ))).mul hq.1)
    (by simp [hp.2.1]) (by simp [hq.2.1])
    (fun s h => by rw [(hq.2.2 s h).1]; exact hq.lower hv s h)
    (fun s h => by rw [(hp.2.2 s h).1,(hq.2.2 s h).1,← dist_eq_norm]; exact hs s h)
  intro s h
  have he := hc s h
  rw [(hp.2.2 s h).1,(hq.2.2 s h).1,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans hv)] at he
  rw [dist_eq_norm,dist_eq_norm]
  exact (le_mul_of_one_le_left (norm_nonneg _) hv).trans he

theorem pressure_cauchy {F P : ℕ → E → ℂ} (hu : IsPreconnected U) (ho : o ∈ U)
    (hv : 1 ≤ v) (hp : ∀ᶠ n in atTop, MeshBound U o v C (F n) (P n))
    (hf : UniformCauchySeqOn F atTop U) : UniformCauchySeqOn P atTop U := by
  rw [Metric.uniformCauchySeqOn_iff] at hf ⊢
  intro ε hε
  let a := Real.exp (-(v*C))
  have ha : 0 < a := Real.exp_pos _
  obtain ⟨N,hN⟩ := hf (min (a/2) (ε/2 * a)) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1 hp
  refine ⟨max N M,fun m hm n hn s hs => ?_⟩
  have he := hN m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  have ht := mesh_gap hu ho hv (hM m (le_trans (le_max_right _ _) hm))
    (hM n (le_trans (le_max_right _ _) hn)) (fun t h => (lt_min_iff.mp (he t h)).1.le) s hs
  have hx := (div_lt_iff₀ ha).mpr (lt_min_iff.mp (he s hs)).2
  exact ht.trans_lt (by unfold a at hx; linarith)

end
end PolymerGas.Pressure
