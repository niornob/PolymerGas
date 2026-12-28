import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Linarith

namespace PolymerGas.Pressure
open Filter Topology Metric
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R r C : ℝ}

omit [NormedSpace ℂ E] in
theorem inner_ball {x : E} (hx : x ∈ closedBall 0 r) :
    ball x (R-r) ⊆ ball 0 R := by
  intro z hz
  rw [mem_ball] at hz ⊢
  rw [mem_closedBall] at hx
  linarith [dist_triangle z x 0]

theorem interior_lipschitz {f : E → ℂ} (hr : r < R)
    (hd : DifferentiableOn ℂ f (ball 0 R)) (hb : ∀ x ∈ ball 0 R, ‖f x‖ ≤ C)
    {x y : E} (hx : x ∈ closedBall 0 r) (hy : y ∈ closedBall 0 r) :
    dist (f x) (f y) ≤ (2*C/(R-r)) * dist x y := by
  have h := hb y (closedBall_subset_ball hr hy)
  have bd (z : E) (hz : z ∈ ball 0 R) : dist (f z) (f y) ≤ 2*C := by
    rw [dist_eq_norm_sub]
    linarith [norm_sub_le (f z) (f y),hb z hz]
  rcases lt_or_ge (dist x y) (R-r) with hl | hl
  · exact Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono (inner_ball hy))
      (fun z hz => mem_closedBall.mpr (bd z (inner_ball hy hz))) (mem_ball.mpr hl)
  have hp := sub_pos.mpr hr
  have hc := (norm_nonneg _).trans h
  apply (bd x (closedBall_subset_ball hr hx)).trans
  exact (div_mul_cancel₀ (2*C) hp.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hl (by positivity))

theorem interior_derivatives {F : ℕ → E → ℂ} (hr : r < R)
    (hd : ∀ n, DifferentiableOn ℂ (F n) (ball 0 R))
    (hu : UniformCauchySeqOn F atTop (ball 0 R)) :
    UniformCauchySeqOn (fun n => fderiv ℂ (F n)) atTop (ball 0 r) := by
  rw [Metric.uniformCauchySeqOn_iff] at hu ⊢
  intro ε hε
  have hp := sub_pos.mpr hr
  let δ := ε * (R-r) / 4
  obtain ⟨k,hk⟩ := hu δ (by unfold δ; positivity)
  refine ⟨k,fun i hi j hj x hx => ?_⟩
  have hsub := inner_ball (R := R) (ball_subset_closedBall hx)
  have hx' := hsub (mem_ball_self hp)
  have hdiff (n : ℕ) := (hd n).differentiableAt (isOpen_ball.mem_nhds hx')
  let g := fun z => F i z - F j z
  have hbg (z : E) (hz : z ∈ ball 0 R) : ‖g z‖ < δ := by
    simpa only [dist_eq_norm_sub] using hk i hi j hj z hz
  have hm : Set.MapsTo g (ball x (R-r)) (closedBall (g x) (2*δ)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub]
    linarith [norm_sub_le (g z) (g x),hbg z (hsub hz),hbg x hx']
  rw [dist_eq_norm_sub, ← ((hdiff i).hasFDerivAt.sub (hdiff j).hasFDerivAt).fderiv]
  apply (Complex.norm_fderiv_le_div_of_mapsTo_ball
    (((hd i).sub (hd j)).mono hsub) hm hp).trans_lt
  rw [div_lt_iff₀ hp]
  unfold δ
  linarith [mul_pos hε hp]

theorem interior_limit {F : ℕ → E → ℂ} {g : E → ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (F n) (ball 0 R))
    (hu : TendstoUniformlyOn F g atTop (ball 0 R)) :
    DifferentiableOn ℂ g (ball 0 R) := by
  intro x hx
  obtain ⟨t,hxt,ht⟩ := exists_between (mem_ball.mp hx)
  have hc := interior_derivatives ht hd hu.uniformCauchySeqOn
  let D y := limUnder atTop (fun n => fderiv ℂ (F n) y)
  have hdlim : TendstoUniformlyOn (fun n => fderiv ℂ (F n)) D atTop (ball 0 t) := by
    apply hc.tendstoUniformlyOn_of_tendsto
    intro y hy
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hy)
    unfold D
    rw [hv.limUnder_eq]
    exact hv
  have hs : ball (0 : E) t ⊆ ball 0 R := ball_subset_ball ht.le
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hdlim
    (fun n y hy => ((hd n).differentiableAt (isOpen_ball.mem_nhds (hs hy))).hasFDerivAt)
    (fun y hy => hu.tendsto_at (hs hy)) (mem_ball.mpr hxt)).differentiableAt.differentiableWithinAt

end
end PolymerGas.Pressure
