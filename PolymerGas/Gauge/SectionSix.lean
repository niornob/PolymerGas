import PolymerGas.Gauge.DuncanSchweinhart
import PolymerGas.Gauge.Transition
import PolymerGas.Gauge.Toric

/-! Theorem 6.2 and Proposition 6.3 with the middle-dimensional
probability limits discharged. The original implications remain available. -/
namespace PolymerGas.Gauge
open Cubical Matrix Filter Topology
open scoped Classical
noncomputable section

theorem spatial_transition_of_odd_prime (N s : ℕ) [Fact N.Prime] (ho : Odd N)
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
  spatial_transition N s (duncan_schweinhart N s) ho β c hβ hc

variable {N : ℕ} [Fact N.Prime] (p : ℕ)
    (α : ∀ n, SliceClass N p n) (ha : ∀ n, α n ≠ 0)
    (o : ∀ n, Listing (PairOf p (α n))) (β k : ℝ)

include ha in
theorem toric_gauge_consequences_of_odd_prime (ho : Odd N)
    (hβ : 0 < β) (hk : 0 < k) :
    (∀ n (y : OpenSet (middle N p n) p),
      (slabEvent p (halfway n) (α n) y ↔ projected p (α n) y) ∧
      conditionalMean (middle N p n) p y (embedSlice p (0 : ZMod (n+3))
        (chosen p (halfway n) (α n) (o n) y).1.val.val) = 0 ∧
      conditionalMean (middle N p n) p y (embedSlice p (halfway n)
        (chosen p (halfway n) (α n) (o n) y).2.val.val) = 0) ∧
    (β*k < threshold N → twoSlabLimits p α o β k 0) ∧
    (threshold N < β*k → twoSlabLimits p α o β k 1) ∧
    (∀ n (η : (sliceTorus N p n).Col (p+1)) (hη : (sliceTorus N p n).d (p+1) η = 0)
      (ξ : (torus (ZMod N) (2*(p+1)+1+1) (n+3)).Col (p+1+1)),
      ξ - productFlux p η ∈ LinearMap.range
        ((torus (ZMod N) (2*(p+1)+1+1) (n+3)).d (p+1)) →
      1 - Real.exp (-β * cost (middle N p n) p β k ξ) =
        event (prcm (β*k) (middle N p n) p) (fun y =>
          ∃ a, evaluate (sliceTorus N p n) p η hη a ≠ 0 ∧ slabEvent p (halfway n) a y)) :=
  toric_gauge_consequences p α ha o β k (duncan_schweinhart N p) ho hβ hk

end
end PolymerGas.Gauge
