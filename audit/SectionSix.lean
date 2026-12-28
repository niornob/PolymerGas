import PolymerGas

#check PolymerGas.Gauge.criticalFloor
#print PolymerGas.Gauge.criticalFloor
#check PolymerGas.Gauge.criticalFloor_pos
#print PolymerGas.Gauge.criticalFloor_pos
#print axioms PolymerGas.Gauge.criticalFloor_pos
#check PolymerGas.Gauge.critical_full_lower
#print PolymerGas.Gauge.critical_full_lower
#print axioms PolymerGas.Gauge.critical_full_lower
#check PolymerGas.Gauge.duncan_schweinhart
#print PolymerGas.Gauge.duncan_schweinhart
#print axioms PolymerGas.Gauge.duncan_schweinhart

#check PolymerGas.Gauge.spatial_transition_of_odd_prime
#print PolymerGas.Gauge.spatial_transition_of_odd_prime
#print axioms PolymerGas.Gauge.spatial_transition_of_odd_prime
#check PolymerGas.Gauge.toric_gauge_consequences_of_odd_prime
#print PolymerGas.Gauge.toric_gauge_consequences_of_odd_prime
#print axioms PolymerGas.Gauge.toric_gauge_consequences_of_odd_prime

namespace PolymerGas.Review
open Gauge Filter Topology
open scoped Classical

example : MiddleInput 3 0 := duncan_schweinhart 3 0

example : criticalFloor 3 0 = ((1:ℝ)/1456)^6 := by
  change ((1/2:ℝ) / ((728 : ℕ) : ℝ)) ^ (6:ℕ) = _
  norm_num

example (t : ℝ) (ht : 0 < t) (h : openProb t < selfDual 3) :
    Tendsto (fun n => event (prcm t (middle 3 0 n) 0)
      (fun y => image (middle 3 0 n) 0 y ≠ ⊥)) atTop (𝓝 0) :=
  (duncan_schweinhart 3 0).below (by decide) t ht h

example (t : ℝ) (ht : 0 < t) (h : selfDual 3 < openProb t) :
    Tendsto (fun n => event (prcm t (middle 3 0 n) 0)
      (fun y => image (middle 3 0 n) 0 y = ⊤)) atTop (𝓝 1) :=
  (duncan_schweinhart 3 0).above (by decide) t ht h

end PolymerGas.Review
