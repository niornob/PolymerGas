import PolymerGas.Gauge.Limits

namespace PolymerGas.Gauge

open Filter Topology

theorem decay_of_packing (r : ℝ) (hr : 0 ≤ r) (hu : r < 1) (D : ℕ) (m : ℕ → ℕ)
    (h : ∀ n, n ≤ m n * D) :
    Filter.Tendsto (fun n => r ^ m n) Filter.atTop (nhds 0) := by
  have hD : 0 < D := by
    by_contra hD
    have hD0 : D = 0 := Nat.eq_zero_of_not_pos hD
    have hbad := h 1
    simp [hD0] at hbad
  have hm : Filter.Tendsto m Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    refine Filter.eventually_atTop.2 ⟨b * D, ?_⟩
    intro n hn
    have hbD : b * D ≤ m n * D := le_trans hn (h n)
    exact Nat.le_of_mul_le_mul_right hbD hD
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr hu).comp hm

end PolymerGas.Gauge
