import PolymerGas.Point.Arithmetic

/-! The two-dimensional source threshold is positive at every positive temperature. It pays for all active-edge terms. -/

namespace PolymerGas.Point
open Filter
open scoped Classical
noncomputable section

variable {N Δ : ℕ} [NeZero N] {q u : ℝ}

def squarePrefactor (N Δ : ℕ) (q : ℝ) :=
  (N:ℝ) * (1+eta Δ q) / (1-vertexQ q)

def squareScale (N : ℕ) (q : ℝ) := (N:ℝ)^4 * Real.exp (2*gamma q) * tilt q

def squareRate (N Δ : ℕ) (q u : ℝ) := squareScale N q * u / eta Δ q

def squareLimit (N Δ : ℕ) (q : ℝ) :=
  eta Δ q / squareScale N q *
    (gamma q / (2 * (1+(Δ:ℝ)) * squarePrefactor N Δ q + gamma q))

def squareSum (N Δ : ℕ) (q u : ℝ) :=
  squarePrefactor N Δ q * squareRate N Δ q u / (1 - squareRate N Δ q u)

structure SquareRegion (N Δ : ℕ) (q u : ℝ) : Prop where
  degree : 0 < Δ
  ratio : 0 < q ∧ q < 1
  source : 0 ≤ u ∧ u < squareLimit N Δ q

theorem square_positive (N : ℕ) [NeZero N] (hd : 0 < Δ) (hq : 0 < q) (hl : q < 1) :
    0 < squareScale N q ∧ 0 < squarePrefactor N Δ q ∧ 0 < squareLimit N Δ q := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have ht := (tilt_range hq hl).1
  have hv := zero_lt_one.trans (tilt_range hq hl).2.2.1
  have he := (eta_power hq hl hd).1
  have hh : 0 < 1 - vertexQ q := sub_pos.mpr (vertex_decay hq hl).2
  unfold squareLimit squareScale squarePrefactor
  exact ⟨by positivity,by positivity,by positivity⟩

theorem square_source_bounds (h : SquareRegion N Δ q u) :
    squareRate N Δ q u < 1 ∧ (1+(Δ:ℝ)) * squareSum N Δ q u < gamma q / 2 := by
  have hp := square_positive N h.degree h.ratio.1 h.ratio.2
  have hg := (tilt_range h.ratio.1 h.ratio.2).1
  have he := (eta_power h.ratio.1 h.ratio.2 h.degree).1
  have hs : u < eta Δ q / squareScale N q *
      (gamma q / (4 * ((1+(Δ:ℝ))/2) * squarePrefactor N Δ q + gamma q)) := by
    refine h.source.2.trans_eq ?_
    unfold squareLimit
    rw [show 4 * ((1+(Δ:ℝ))/2) = 2 * (1+Δ) by ring]
  obtain ⟨hr,hb⟩ := source_ratio he hp.1 hg (by positivity) hp.2.1 hs
  change (1+(Δ:ℝ))/2 * squareSum N Δ q u < gamma q/4 at hb
  exact ⟨hr,by linarith⟩

theorem square_interval (N : ℕ) [NeZero N] (hd : 0 < Δ) {β B : ℝ} (hb : 0 < β) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 ≤ s → s < ε →
      SquareRegion N Δ (ratio N β B) (Real.exp (β*s)-1) := by
  have hq := ratio_strict (N := N) hb hB
  have hu := (square_positive N hd hq.1 hq.2).2.2
  let a := squareLimit N Δ (ratio N β B)
  have ho : 1 < 1+a := lt_add_of_pos_right _ hu
  refine ⟨Real.log (1+a)/β,div_pos (Real.log_pos ho) hb,?_⟩
  intro s h0 h
  refine ⟨hd,hq,sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hb.le h0)),?_⟩
  have hh := Real.exp_lt_exp.mpr ((lt_div_iff₀ hb).mp h)
  rw [Real.exp_log (zero_lt_one.trans ho),mul_comm] at hh
  change Real.exp (β*s)-1 < a
  linarith

end
end PolymerGas.Point
