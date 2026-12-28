import PolymerGas.Gauge.ElectricMiddle

/-! Theorem 6.2. At dimension 2(s+2), magnetic field degree s+1
and electric field degree s+3 exhaust the two cases. The coupling
c is K in the first case and J in the second. -/
namespace PolymerGas.Gauge
open Filter Topology
noncomputable section

theorem spatial_transition (N s : ℕ) [Fact N.Prime] (ds : MiddleInput N s) (ho : Odd N)
    (β c : ℝ) (hβ : 0 < β) (hc : 0 < c) :
    (∀ ξ : ∀ n, (middle N s n).Col (s+1+1),
      (∀ n, (middle N s n).d (s+1+1) (ξ n) = 0) →
      (∀ n, ξ n ∉ LinearMap.range ((middle N s n).d (s+1))) →
      (β*c < threshold N →
        Tendsto (fun n => cost (middle N s n) s β c (ξ n)) atTop (𝓝 0)) ∧
      (threshold N < β*c →
        Tendsto (fun n => cost (middle N s n) s β c (ξ n)) atTop atTop)) ∧
    (threshold N < β*c → Tendsto (middleWinding N s β c) atTop (𝓝 0)) ∧
    (∀ a : ∀ n, (middle N s n).Col (↑(s+2 : ℕ)),
      (∀ n, (middle N s n).boundary (s+1) (a n) = 0) →
      (∀ n, a n ∉ LinearMap.range ((middle N s n).boundary (↑(s+2 : ℕ)))) →
      (β*c < threshold N →
        Tendsto (fun n => electricCost s n β c (a n)) atTop (𝓝 0)) ∧
      (threshold N < β*c →
        Tendsto (fun n => electricCost s n β c (a n)) atTop atTop)) ∧
    (threshold N < β*c →
      Tendsto (fun n => electricProb N (2*(s+2)) (n+3) s rfl β c) atTop (𝓝 0)) :=
  ⟨fun ξ hz hn => ⟨magnetic_below N s ds ho β c hβ hc ξ hz,
    magnetic_above N s ds ho β c hβ hc ξ hz hn⟩,
    magnetic_winding N s ds ho β c hβ hc,
    fun a hz hn => ⟨electric_below s N ds ho β c hβ hc a hz,
      electric_above s N ds ho β c hβ hc a hz hn⟩,
    electric_winding s N ds ho β c hβ hc⟩

end
end PolymerGas.Gauge
