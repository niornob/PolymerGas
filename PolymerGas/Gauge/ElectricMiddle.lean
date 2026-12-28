import PolymerGas.Gauge.ElectricEvent
import PolymerGas.Gauge.Middle

/-! Electric part of Theorem 6.2. The primal field degree is P = s+3,
the dual degree is s+1, and d = 2P−2. -/
namespace PolymerGas.Gauge
open Cubical Filter Topology
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (s n : ℕ)
local notation "d₀" => 2*(s+2)
local notation "L₀" => n+3

def electricLabel (a : (middle N s n).Col (↑(s+2 : ℕ))) :=
  removeSigns N (2*(s+2)) (n+3) (s+1+1) (signedLabel s rfl a)

omit [NeZero N] in
theorem electric_closed (a : (middle N s n).Col (↑(s+2 : ℕ)))
    (ha : (middle N s n).boundary (s+1) a = 0) :
    (middle N s n).d (s+1+1) (electricLabel s n a) = 0 := by
  unfold electricLabel middle
  rw [signs_d, signed_closed _ _ _ ha, map_zero]

theorem electric_nontrivial (a : (middle N s n).Col (↑(s+2 : ℕ)))
    (ha : a ∉ LinearMap.range ((middle N s n).boundary (↑(s+2 : ℕ)))) :
    electricLabel s n a ∉ LinearMap.range ((middle N s n).d (s+1)) := by
  unfold electricLabel middle
  rw [signs_range, signed_exact]
  exact ha

def electricCost (β j : ℝ) (a : (middle N s n).Col (↑(s+2 : ℕ))) :=
  cost (middle N s n) s β j (electricLabel s n a)

theorem electric_cost_trace (M : ℕ) [NeZero M] (β j : ℝ) (hβ : 0 < β)
    (K : (middle N s n).cell (↑(s+2 : ℕ)+1+1) → ℝ)
    (a : (middle N s n).Col (↑(s+2 : ℕ))) :
    (Real.exp (-β * electricCost s n β j a) : ℂ) =
      electricTrace (middle N s n) (s+2) M j β K a /
      electricTrace (middle N s n) (s+2) M j β K 0 := by
  rw [electricCost, exp_cost _ _ _ _ _ hβ]
  unfold electricLabel middle
  rw [signs_ratio, electric_ratio (electricPair N (d₀) (L₀) s rfl) (by omega)]
  rfl

section
variable (m : ℕ) [Fact m.Prime] (ds : MiddleInput m s) (ho : Odd m)
    (β j : ℝ) (hβ : 0 < β) (hj : 0 < j)
    (a : ∀ l, (middle m s l).Col (↑(s+2 : ℕ)))
    (hc : ∀ l, (middle m s l).boundary (s+1) (a l) = 0)
    (hn : ∀ l, a l ∉ LinearMap.range ((middle m s l).boundary (↑(s+2 : ℕ))))

include ds ho hβ hj

include hc in
theorem electric_below (h : β*j < threshold m) :
    Tendsto (fun l => electricCost s l β j (a l)) atTop (𝓝 0) :=
  magnetic_below m s ds ho β j hβ hj (fun l => electricLabel s l (a l))
    (fun l => electric_closed s l _ (hc l)) h

include hc hn in
theorem electric_above (h : threshold m < β*j) :
    Tendsto (fun l => electricCost s l β j (a l)) atTop atTop :=
  magnetic_above m s ds ho β j hβ hj (fun l => electricLabel s l (a l))
    (fun l => electric_closed s l _ (hc l)) (fun l => electric_nontrivial s l _ (hn l)) h

theorem electric_winding (h : threshold m < β*j) :
    Tendsto (fun l => electricProb m (2*(s+2)) (l+3) s rfl β j) atTop (𝓝 0) := by
  apply squeeze_zero (middle_above m s ds ho β j hβ hj h)
  intro l
  exact electric_bound s rfl β j (mul_pos hβ hj).le

end
end
end PolymerGas.Gauge
