import PolymerGas.Point.Radius

/-! At fixed temperature the uniform charge contribution tends to zero. The resulting scalar majorant fits the polymer cost. -/

namespace PolymerGas.Point
open Filter
open scoped Classical
noncomputable section

variable {N Δ D : ℕ} [NeZero N] {q x u : ℝ}

theorem uniform_decay (N : ℕ) {D : ℕ} (hd : 0 < D) {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    Tendsto (fun L : ℕ => uniformSum N D L q (gamma q)) atTop (nhds 0) := by
  have ht := (tilt_range hq hl).2.2.1
  have hr : q * Real.exp (2 * gamma q) < 1 :=
    (le_mul_of_one_le_right (by positivity) ht.le).trans_lt (vertex_decay hq hl).2
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).comp
    (tendsto_pow_atTop (α := ℕ) hd.ne')
  simpa only [mul_zero] using hh.const_mul ((N-1 : ℕ) : ℝ)

theorem scalar_cost {γ C S₁ S₂ S₃ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1)
    (h₁ : C*S₁ < γ/4) (h₂ : C*S₂ < 1/4) (h₃ : C*S₃ < γ/4) (v k n : ℕ) :
    C * (((v:ℝ)+k+n) * (S₁+S₃) + ((k:ℝ)+n) * S₂) ≤ rootCost γ v k n := by
  have hv : C * (S₁+S₃) ≤ γ := by linarith
  have hk : C * (S₁+S₃) + C*S₂ ≤ 1 := by linarith
  unfold rootCost
  linarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) v),
    mul_le_mul_of_nonneg_right hk (show (0:ℝ) ≤ k + (n:ℝ) by positivity)]

theorem eventually_cost (h : Hybrid N Δ D q x u) :
    ∀ᶠ L : ℕ in atTop, ∀ v k n : ℕ,
    interactionCost Δ D * (((v:ℝ)+k+n) * (uniformSum N D L q (gamma q) + edgeSum N Δ D q x u) +
      ((k:ℝ)+n) * faceSum N Δ D x) ≤ rootCost (gamma q) v k n := by
  have hh := (uniform_decay N (show 0 < D from lt_of_lt_of_le (by decide : 0 < 3) h.dimension)
    h.ratio.1 h.ratio.2).const_mul (interactionCost Δ D)
  rw [mul_zero] at hh
  have ht := tilt_range h.ratio.1 h.ratio.2
  filter_upwards [hh.eventually (gt_mem_nhds (div_pos ht.1 (by norm_num : (0:ℝ) < 4)))] with L hL
  exact scalar_cost ht.1 ht.2.1 hL
    (static_bounds h.ratio.1 h.ratio.2 h.static.1 h.static.2).2.2 (source_bounds h).2

end
end PolymerGas.Point
