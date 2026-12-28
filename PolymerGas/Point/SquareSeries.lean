import PolymerGas.Point.SquareTilt

/-! Summing the two geometric series conditional on the fixed-count estimate for an active family. -/

namespace PolymerGas.Point
open Filter
open scoped Classical
noncomputable section

variable {N Δ : ℕ} [NeZero N] {q u : ℝ}

theorem square_series {I : Type} (S : Finset I) (w : I → ℝ) (V K : I → ℕ)
    (h : SquareRegion N Δ q u) (hk : ∀ i ∈ S, 1 ≤ K i)
    (hc : ∀ v k (T : Finset I), T ⊆ S → (∀ i ∈ T, V i = v) → (∀ i ∈ T, K i = k) →
      T.card ≤ squareCount N Δ v k)
    (hw : ∀ i ∈ S, w i ≤ (q^(V i) * u^(K i)) *
      Real.exp (2 * squareCost (gamma q) (V i) (K i))) :
    (∑ i ∈ S, w i) ≤ squareSum N Δ q u := by
  have he := (eta_power h.ratio.1 h.ratio.2 h.degree).1
  have hp := square_positive N h.degree h.ratio.1 h.ratio.2
  have hr : 0 ≤ squareRate N Δ q u :=
    div_nonneg (mul_nonneg hp.1.le h.source.1) he.le
  have hQ := vertex_decay h.ratio.1 h.ratio.2
  have hq := h.ratio.1
  have hu := h.source.1
  have ht := zero_lt_one.trans (tilt_range h.ratio.1 h.ratio.2).2.2.1
  refine (geometric_fibers S w K hr (square_source_bounds h).1 hp.2.1.le hk ?_).trans_eq ?_
  · intro k T hT hK
    refine (geometric_fibers T w V (q := vertexQ q) (by unfold vertexQ vertexRate; positivity)
      hQ.2 (C := N * (1+eta Δ q) * squareRate N Δ q u ^ k) (by positivity)
      (fun _ _ => Nat.zero_le _) ?_).trans_eq ?_
    · intro v F hF hV
      have hh := hF.trans hT
      have hb := hc v k F hh hV (fun i hi => hK i (hF hi))
      refine (Finset.sum_le_card_nsmul F w (q^v * u^k * Real.exp (2 * squareCost (gamma q) v k)) (fun i hi => ?_)).trans ?_
      · exact (hw i (hh hi)).trans_eq (by rw [hV i hi,hK i (hF hi)])
      rw [nsmul_eq_mul,mul_right_comm _ (squareRate _ _ _ _ ^ k)]
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)) ?_
      rw [← mul_assoc]
      exact square_tilt N Δ v k h.degree h.ratio.1 h.ratio.2 hu
    · unfold squarePrefactor
      ring
  · unfold squareSum
    ring

end
end PolymerGas.Point
