import PolymerGas.Point.SquareRadius

/-! The edge query bound and four center labels per active edge give the two geometric rates. -/

namespace PolymerGas.Point
open Filter
open scoped Classical
noncomputable section

variable {N Δ : ℕ} [NeZero N] {q u : ℝ}

def squareCount (N Δ v k : ℕ) := (Δ * (v+k) + 1).choose k * N^(1+4*k)

def squareCost (γ : ℝ) (v k : ℕ) := γ * ((v:ℝ)+k)

theorem square_tilt (N Δ v k : ℕ) {q u : ℝ}
    (hd : 0 < Δ) (hq : 0 < q) (hl : q < 1) (hu : 0 ≤ u) :
    (squareCount N Δ v k : ℝ) * (q^v * u^k) * Real.exp (2 * squareCost (gamma q) v k) ≤
      N * (1+eta Δ q) * vertexQ q ^ v * squareRate N Δ q u ^ k := by
  obtain ⟨he,ht⟩ := eta_power hq hl hd
  have hc := choose_tilt he (Δ * (v+k) + 1) k
  rw [pow_succ,pow_mul,ht] at hc
  have ha : Real.exp (2 * squareCost (gamma q) v k) =
      Real.exp (2 * gamma q)^v * Real.exp (2 * gamma q)^k := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,squareCost]
    congr 1
    ring
  rw [squareCount,Nat.cast_mul,Nat.cast_pow,ha]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  simp only [vertexQ,vertexRate,squareRate,squareScale,pow_add,pow_mul,pow_one,
    mul_pow,div_eq_mul_inv]
  ring

theorem square_eventual_cost (h : SquareRegion N Δ q u) :
    ∀ᶠ L : ℕ in atTop, ∀ v k : ℕ,
      (1+(Δ:ℝ)) * ((v:ℝ)+k) * (uniformSum N 2 L q (gamma q) + squareSum N Δ q u)
        ≤ squareCost (gamma q) v k := by
  have hh := (uniform_decay N (by decide : 0 < 2) h.ratio.1 h.ratio.2).const_mul (1+(Δ:ℝ))
  rw [mul_zero] at hh
  have hg := (tilt_range h.ratio.1 h.ratio.2).1
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos hg))] with L hL
  intro v k
  have hs : (1+(Δ:ℝ)) * (uniformSum N 2 L q (gamma q) + squareSum N Δ q u) ≤ gamma q := by
    rw [mul_add]
    linarith [(square_source_bounds h).2]
  rw [mul_right_comm,squareCost]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

end
end PolymerGas.Point
