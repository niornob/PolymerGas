import PolymerGas.Gauge.CocycleCount
import PolymerGas.Gauge.FiniteRank
import PolymerGas.Gauge.Events

/-! The plaquette random-cluster law with its Betti-number weight. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

variable {N : ℕ} [Fact N.Prime] (t : ℝ) (X : Cellular (ZMod N)) (p : ℕ) (y : OpenSet X p)

def betti := Module.finrank (ZMod N) (skeleton X p y).H

theorem flat_card :
    Nat.card (flat X p y) = Nat.card (LinearMap.range (X.d p)) * N ^ betti X p y := by
  letI : Finite (skeleton X p y).Cycle := by
    change Finite ↥(LinearMap.ker (X.boundary p))
    infer_instance
  letI : Finite (skeleton X p y).H :=
    Finite.of_surjective _ (skeleton X p y).proj_surj
  rw [cocycle_count, prime_card (N := N) (skeleton X p y).H, betti]

def clusterWeight := bernoulli t X p y * (N : ℝ) ^ betti X p y
def clusterSum := ∑ y, clusterWeight t X p y
def prcm := clusterWeight t X p y / clusterSum t X p

theorem cluster_mass :
    openLaw t X p y * normalizer t X p =
      (Nat.card (LinearMap.range (X.d p)) : ℝ) * clusterWeight t X p y := by
  rw [openLaw, flat_card, mul_assoc, div_mul_cancel₀ _ (normalizer_pos _ _ _).ne',
    Nat.cast_mul, Nat.cast_pow, clusterWeight]
  ring

theorem cluster_normalization :
    normalizer t X p = (Nat.card (LinearMap.range (X.d p)) : ℝ) * clusterSum t X p := by
  rw [clusterSum, Finset.mul_sum]
  simp only [← cluster_mass, ← Finset.sum_mul, open_total, one_mul]

theorem cluster_pos : 0 < clusterSum t X p := by
  have hn := normalizer_pos t X p
  rw [cluster_normalization] at hn
  exact pos_of_mul_pos_right hn (Nat.cast_nonneg _)

theorem open_eq_prcm : openLaw t X p y = prcm t X p y := by
  have h := cluster_mass t X p y
  rw [cluster_normalization, mul_left_comm] at h
  have hne : (Nat.card (LinearMap.range (X.d p)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact (eq_div_iff (cluster_pos _ _ _).ne').mpr (mul_left_cancel₀ hne h)

theorem prcm_nonneg (ht : 0 ≤ t) : 0 ≤ prcm t X p y := by
  rw [← open_eq_prcm]
  exact open_nonneg t X p ht y

theorem prcm_total : ∑ y, prcm t X p y = 1 := by
  simp only [← open_eq_prcm, open_total]

theorem prcm_events :
    nonzeroProb t X p = event (prcm t X p) (fun u => image X p u ≠ ⊥) ∧
    ontoProb t X p = event (prcm t X p) (fun u => image X p u = ⊤) := by
  have he : openLaw t X p = prcm t X p := funext (open_eq_prcm t X p)
  rw [nonzeroProb, ontoProb, he]
  exact ⟨rfl,rfl⟩

end
end PolymerGas.Gauge
