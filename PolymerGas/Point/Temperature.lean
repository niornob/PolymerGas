import PolymerGas.Point.Radius

/-! For every sufficiently low positive temperature there is a strictly positive interval of allowed source sizes. -/

namespace PolymerGas.Point
open Filter
open scoped Classical
noncomputable section

variable {N Δ D : ℕ} [NeZero N] {q x u : ℝ}

def coldLimit (N Δ D : ℕ) :=
  min (1 / ((2:ℝ)^(Δ+D) * N * Real.exp 2 * 2))
    (1 / ((1+4*interactionCost Δ D) * 2^D * treeRate Δ * N * Real.exp 2))

theorem cold_limit (Δ D : ℕ) (hq : 0 < q) (hl : q < 1) :
    0 < coldLimit N Δ D ∧ coldLimit N Δ D ≤ staticLimit N Δ D q := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have ht := tilt_range hq hl
  have ht' := zero_lt_one.trans ht.2.2.1
  have hd : 0 < treeRate Δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc := cost_pos Δ D
  refine ⟨by unfold coldLimit; positivity,min_le_min ?_ le_rfl⟩
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left ht.2.2.2 (by positivity))

theorem allowed_interval (hD : 3 ≤ D) (hd : 0 < Δ) {β A B : ℝ} (hb : 0 < β) (hB : 0 < B)
    (hs : Real.exp (-β*A) < staticLimit N Δ D (ratio N β B)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 ≤ s → s < ε →
      Hybrid N Δ D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1) := by
  have hq := ratio_strict (N := N) hb hB
  have hu := source_limit_pos hd hq.1 hq.2 (Real.exp_pos _) hs
  let u := sourceLimit N Δ D (ratio N β B) (Real.exp (-β*A))
  have ho : 1 < 1+u := lt_add_of_pos_right _ hu
  refine ⟨Real.log (1+u)/β,div_pos (Real.log_pos ho) hb,?_⟩
  intro s h0 h
  refine ⟨hD,hd,hq,⟨Real.exp_pos _,hs⟩,sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hb.le h0)),?_⟩
  have hh := Real.exp_lt_exp.mpr ((lt_div_iff₀ hb).mp h)
  rw [Real.exp_log (zero_lt_one.trans ho),mul_comm] at hh
  change Real.exp (β*s)-1 < u
  linarith

theorem cold_region (N : ℕ) [NeZero N] (hD : 3 ≤ D) (hd : 0 < Δ)
    {A B : ℝ} (ha : 0 < A) (hB : 0 < B) :
    ∀ᶠ β : ℝ in atTop, ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 ≤ s → s < ε →
      Hybrid N Δ D (ratio N β B) (Real.exp (-β*A)) (Real.exp (β*s)-1) := by
  have hn : 0 < coldLimit N Δ D := (cold_limit Δ D (N := N) (q := 1/2)
    (by norm_num) (by norm_num)).1
  have hh : Tendsto (fun β : ℝ => Real.exp (-β*A)) atTop (nhds 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ha)
  filter_upwards [eventually_gt_atTop (0:ℝ),hh.eventually (gt_mem_nhds hn)] with β hb hx
  have hq := ratio_strict (N := N) hb hB
  exact allowed_interval hD hd hb hB (hx.trans_le (cold_limit Δ D hq.1 hq.2).2)

end
end PolymerGas.Point
