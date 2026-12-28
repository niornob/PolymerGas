import PolymerGas.Gauge.RandomCluster
import PolymerGas.Gauge.Threshold
import PolymerGas.Gauge.Components
import PolymerGas.Gauge.Limits
import PolymerGas.Cubical.Closure

/-! Magnetic part of Theorem 6.2. The two probability limits from cited
Theorem 6.1 are hypotheses on the normalized plaquette random-cluster law.
The field degree is P = p+1. The side length runs through n+3. -/
namespace PolymerGas.Gauge
open Filter Topology
open scoped Classical
noncomputable section

def middle (N p n : ℕ) := Cubical.torus (ZMod N) (2*(p+2)) (n+3)

variable (N : ℕ) [Fact N.Prime] (p : ℕ)

def selfDual := Real.sqrt N / (1 + Real.sqrt N)
def threshold := Real.log (1 + Real.sqrt N)

/-- The only external input for the magnetic transition. -/
structure MiddleInput : Prop where
  below : Odd N → ∀ t : ℝ, 0 < t → openProb t < selfDual N →
    Tendsto (fun n => event (prcm t (middle N p n) p)
      (fun y => image (middle N p n) p y ≠ ⊥)) atTop (𝓝 0)
  above : Odd N → ∀ t : ℝ, 0 < t → selfDual N < openProb t →
    Tendsto (fun n => event (prcm t (middle N p n) p)
      (fun y => image (middle N p n) p y = ⊤)) atTop (𝓝 1)

def middleWinding (β k : ℝ) (n : ℕ) :=
  windingProb (Cubical.dual (ZMod N) (2*(p+2)) (n+3)) p
    (Cubical.contact (2*(p+2)) (n+3) (((2*(p+2) : ℕ) : ℤ) - ((p : ℤ)+1+1))) β k

variable (ds : MiddleInput N p) (ho : Odd N) (β k : ℝ) (hβ : 0 < β) (hk : 0 < k)
    (ξ : ∀ n, (middle N p n).Col (p+1+1))
    (hc : ∀ n, (middle N p n).d (p+1+1) (ξ n) = 0)
    (hn : ∀ n, ξ n ∉ LinearMap.range ((middle N p n).d (p+1)))

include ds ho hβ hk

theorem middle_below (h : β*k < threshold N) :
    Tendsto (fun n => nonzeroProb (β*k) (middle N p n) p) atTop (𝓝 0) := by
  simp_rw [(prcm_events (β*k) (middle N p _) p).1]
  exact ds.below ho _ (mul_pos hβ hk) ((below_sd _ _ (Real.sqrt_nonneg _)).mpr h)

theorem middle_above (h : threshold N < β*k) :
    Tendsto (fun n => ontoProb (β*k) (middle N p n) p) atTop (𝓝 1) := by
  simp_rw [(prcm_events (β*k) (middle N p _) p).2]
  exact ds.above ho _ (mul_pos hβ hk) ((above_sd _ _ (Real.sqrt_nonneg _)).mpr h)

include hc in
theorem magnetic_below (h : β*k < threshold N) :
    Tendsto (fun n => cost (middle N p n) p β k (ξ n)) atTop (𝓝 0) := by
  have ht := (mul_pos hβ hk).le
  exact log_below β (middle_below N p ds ho β k hβ hk h) (r := fun n =>
    ratio (β*k) (middle N p n) p (ξ n)) fun n =>
      ⟨twist_lower _ _ _ ht _ (hc n), ratio_le_one _ _ _ ht _⟩

include hc hn in
theorem magnetic_above (h : threshold N < β*k) :
    Tendsto (fun n => cost (middle N p n) p β k (ξ n)) atTop atTop := by
  have ht := (mul_pos hβ hk).le
  exact log_above β hβ (middle_above N p ds ho β k hβ hk h) (r := fun n =>
    ratio (β*k) (middle N p n) p (ξ n)) fun n =>
      ⟨ratio_pos _ _ _ _, twist_upper _ _ _ ht _ (hc n) (hn n)⟩

theorem magnetic_winding (h : threshold N < β*k) :
    Tendsto (middleWinding N p β k) atTop (𝓝 0) := by
  apply squeeze_zero (middle_above N p ds ho β k hβ hk h)
  intro n
  exact component_bound _ p _ (Cubical.dual_localRows (ZMod N) (2*(p+2)) (n+3) _)
    β k (mul_pos hβ hk).le

end
end PolymerGas.Gauge
