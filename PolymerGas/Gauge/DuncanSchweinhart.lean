import PolymerGas.Percolation.CurveLimits
import PolymerGas.Percolation.ClassLaw

/-! The fixed-probability middle-dimensional theorem for the ordinary
plaquette random-cluster law on the periodic grid. -/
namespace PolymerGas.Gauge
open Cubical
open scoped Classical
noncomputable section
variable (N p : ℕ) [Fact N.Prime]
local notation "b" => Nat.choose (2*(p+2)) (p+2)

def criticalFloor (N p : ℕ) :=
  ((1/2:ℝ) / ((N ^ ((2*(p+2)).choose (p+2)) - 1 : ℕ) : ℝ)) ^ ((2*(p+2)).choose (p+2))

theorem criticalFloor_pos : 0 < criticalFloor N p := by
  have hb : 0 < b := Nat.choose_pos (by omega)
  have hn : 1 < N ^ b := one_lt_pow₀ (Fact.out : N.Prime).one_lt hb.ne'
  have hd : 0 < N ^ b - 1 := by omega
  unfold criticalFloor
  positivity

theorem critical_full_lower (ho : Odd N) (n : ℕ) :
    criticalFloor N p ≤ imageCurve N p true n (criticalOdds N) := by
  let D := Directions (2*(p+2)) ((p:ℤ)+1+1)
  have hD : Fintype.card D = b := direction_count _ _ _ (by omega)
  have hd : 0 < Fintype.card D := hD.symm ▸ (Nat.choose_pos (by omega) : 0 < b)
  have hv : Fintype.card (D → ZMod N) = N ^ b := by
    rw [Fintype.card_fun, ZMod.card, hD]
  have h := class_lower_bound (d := 2*(p+2)) (L := n+3) p (criticalOdds N) ho hd
  rw [hv, hD] at h
  apply le_trans _ h
  apply pow_le_pow_left₀ (by positivity)
  have hl := middle_critical_lower N p n
  exact div_le_div_of_nonneg_right (hl.1.trans hl.2) (Nat.cast_nonneg _)

/-- Both strict regimes of the middle-dimensional transition, with the
oddness premise in the two fields exactly as in the original interface. -/
theorem duncan_schweinhart : MiddleInput N p := by
  by_cases ho : Odd N
  · exact middle_of_critical_full N p (criticalFloor_pos N p) (critical_full_lower N p ho)
  · exact ⟨fun h => (ho h).elim, fun h => (ho h).elim⟩

end
end PolymerGas.Gauge
