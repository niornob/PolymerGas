import PolymerGas.Gauge.FixedBound
import PolymerGas.Gauge.Middle
import PolymerGas.Gauge.Agreement
import PolymerGas.Gauge.Decay

/-! A pair fixed in advance loses its correlation at every finite coupling. -/
namespace PolymerGas.Gauge
open Filter Topology Duality Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [Fact N.Prime] (p : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (u v : ∀ n, (middle N p n).Col (p+1))
    (hu : ∀ n, winds p (u n)) (hv : ∀ n, winds p (v n))
    (hs : ∀ n, Disjoint (sitesOf p (u n)) (sitesOf p (v n)))

def fixedCorrelation (n : ℕ) :=
  event (openLaw t (middle N p n) p) (fills (middle N p n) p (u n - v n))

include ht hu hv hs in
theorem fixed_limit : Tendsto (fixedCorrelation p t u v) atTop (𝓝 0) := by
  have he (n : ℕ) : ∃ m : ℕ, n ≤ m * discardCount p ∧
      fixedCorrelation p t u v n ≤ hitRate t (incidentCount p) ^ m := by
    obtain ⟨m,hm,hb⟩ := packed_bound p rfl t ht (u n - v n)
    have h := (pair_sites p (u n) (v n) (hu n) (hv n) (hs n)).trans hm
    have hl : n+3 ≤ (n+3)^(p+1) := Nat.le_self_pow (by omega) _
    exact ⟨m, by omega, hb⟩
  choose m hm hb using he
  have hr := hit_rate_range t ht (incidentCount p)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (decay_of_packing _ hr.1 hr.2 _ m hm) (fun n => event_nonneg (open_nonneg _ _ _ ht) _) hb

include ht hu hv hs in
theorem agreement_limit :
    Tendsto (fun n => agreement t (middle N p n) p (u n) (v n)) atTop (𝓝 (N : ℝ)⁻¹) := by
  simp_rw [agreement_value]
  have h := (fixed_limit p t ht u v hu hv hs).const_mul (1 - (N : ℝ)⁻¹)
  simpa only [fixedCorrelation, mul_zero, add_zero] using h.const_add (N : ℝ)⁻¹

include hu hv hs in
theorem fixed_reading_limit (β k : ℝ) (hk : 0 ≤ β*k)
    (J : ∀ n, (middle N p n).cell p → ℝ) :
    Tendsto (fun n => reading β (H (middle N p n) p (J n) (fun _ => k))
      (wilson (middle N p n) p (u n) * wilson (middle N p n) p (-(v n)))) atTop (𝓝 0) := by
  simp_rw [pair_reading]
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (fixed_limit p (β*k) hk u v hu hv hs)
  simpa only [Function.comp_def, fixedCorrelation, Complex.ofReal_zero] using h

end
end PolymerGas.Gauge
