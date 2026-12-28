import PolymerGas.Point.Hybrid

/-! The strict source threshold gives a positive admissible interval and controls the third rooted sum. -/

namespace PolymerGas.Point
open Gas Cubical
open scoped Classical
noncomputable section

variable {N Δ D : ℕ} [NeZero N] {q x u : ℝ}

theorem source_ratio {u a b γ C P : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < γ) (hc : 0 < C) (hp : 0 < P)
    (hs : u < a/b * (γ / (4*C*P+γ))) :
    b*u/a < 1 ∧ C * (P * (b*u/a) / (1-b*u/a)) < γ/4 := by
  have he : b*u/a < γ / (4*C*P+γ) := by
    rw [div_lt_iff₀ ha,mul_comm b,← lt_div_iff₀ hb]
    exact hs.trans_eq (by ring)
  have hl := he.trans ((div_lt_one (by positivity)).mpr (by nlinarith [mul_pos hc hp]))
  rw [lt_div_iff₀ (by positivity)] at he
  refine ⟨hl,?_⟩
  rw [← mul_div_assoc,div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem prefactor_pos (hd : 0 < Δ) (hq : 0 < q) (hl : q < 1) (hx : 0 < x)
    (hs : x < staticLimit N Δ D q) :
    0 < prefactor N (eta Δ q) (vertexQ q) (faceX N Δ D q x) := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have he := (eta_power hq hl hd).1
  have hq' : 0 < 1 - vertexQ q := sub_pos.mpr (vertex_decay hq hl).2
  have hx' := sub_pos.mpr (static_bounds hq hl hx hs).1
  unfold prefactor
  positivity

theorem source_limit_pos (hd : 0 < Δ) (hq : 0 < q) (hl : q < 1) (hx : 0 < x)
    (hs : x < staticLimit N Δ D q) : 0 < sourceLimit N Δ D q x := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have he := (eta_power hq hl hd).1
  have ht := tilt_range hq hl
  have ht' : 0 < tilt q := zero_lt_one.trans ht.2.2.1
  have hg := ht.1
  have hc := cost_pos Δ D
  have hp := prefactor_pos hd hq hl hx hs
  unfold sourceLimit
  positivity

theorem source_bounds (h : Hybrid N Δ D q x u) :
    edgeU N Δ D q x u < 1 ∧ interactionCost Δ D * edgeSum N Δ D q x u < gamma q / 4 := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have he := (eta_power h.ratio.1 h.ratio.2 h.degree).1
  have ht := tilt_range h.ratio.1 h.ratio.2
  have ht' : 0 < tilt q := zero_lt_one.trans ht.2.2.1
  have hx := h.static.1
  have hp := prefactor_pos h.degree h.ratio.1 h.ratio.2 hx h.static.2
  have hh := source_ratio
    (show 0 < eta Δ q * x^(2*(D-1)) by positivity)
    (show 0 < (2:ℝ)^(Δ+D) * (N:ℝ)^2 * Real.exp 2 * tilt q by positivity)
    ht.1 (cost_pos Δ D) hp h.source.2
  have hu : edgeU N Δ D q x u =
      (2:ℝ)^(Δ+D) * (N:ℝ)^2 * Real.exp 2 * tilt q * u / (eta Δ q * x^(2*(D-1))) := by
    simp only [edgeU,edgeRate,edgePenalty,div_eq_mul_inv,mul_inv]
    ring
  rw [edgeSum,activeSum,hu]
  exact hh

end
end PolymerGas.Point
