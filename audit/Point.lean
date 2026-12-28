import PolymerGas

open PolymerGas PolymerGas.Point
open scoped Classical
noncomputable section

#check PolymerGas.Point.Insertion
#check PolymerGas.Point.power
#check PolymerGas.Point.amplitude
#check PolymerGas.Point.history
#check PolymerGas.Point.emptyHistory
#check PolymerGas.Point.Slots
#check PolymerGas.Point.EdgeHistory
#check PolymerGas.Point.shiftPower
#check PolymerGas.Point.clockPower
#check PolymerGas.Point.sources
#check PolymerGas.Point.edgeWeight
#check PolymerGas.Point.faceWeight
#check PolymerGas.Point.edgeAt
#check PolymerGas.Point.untouched
#check PolymerGas.Point.syndromeProjector
#check PolymerGas.Point.fiberTrace
#check PolymerGas.Point.Layer
#check PolymerGas.Point.jump
#check PolymerGas.Point.layerWeight
#check PolymerGas.Point.exponent
#check PolymerGas.Point.sourceWeight
#check PolymerGas.Point.pointFactor
#check PolymerGas.Point.trajectory
#check PolymerGas.Point.drift
#check PolymerGas.Point.localProduct
#check PolymerGas.Point.vertexWeight
#check PolymerGas.Point.orderingPhase
#check PolymerGas.Point.reference
#check PolymerGas.Point.spatialWeight
#check PolymerGas.Point.starMass
#check PolymerGas.Point.starWeight
#check PolymerGas.Point.starNorm
#check PolymerGas.Point.starBase
#check PolymerGas.Point.ratio
#check PolymerGas.Point.characterFactor
#check PolymerGas.Point.charge
#check PolymerGas.Point.xi
#check PolymerGas.Point.nu
#check PolymerGas.Point.shifts
#check PolymerGas.Point.pathWeight
#check PolymerGas.Point.pathTerm

#check PolymerGas.Point.positive_orders
#print PolymerGas.Point.positive_orders
#print axioms PolymerGas.Point.positive_orders

#check PolymerGas.Point.insertion_sum
#print PolymerGas.Point.insertion_sum
#print axioms PolymerGas.Point.insertion_sum

#check PolymerGas.Point.insertion_mass
#print PolymerGas.Point.insertion_mass
#print axioms PolymerGas.Point.insertion_mass

#check PolymerGas.Point.active_mass
#print PolymerGas.Point.active_mass
#print axioms PolymerGas.Point.active_mass

#check PolymerGas.Point.inactive_powers
#print PolymerGas.Point.inactive_powers
#print axioms PolymerGas.Point.inactive_powers

#check PolymerGas.Point.active_edge
#print PolymerGas.Point.active_edge
#print axioms PolymerGas.Point.active_edge

#check PolymerGas.Point.group_power
#print PolymerGas.Point.group_power
#print axioms PolymerGas.Point.group_power

#check PolymerGas.Point.shift_insertions
#print PolymerGas.Point.shift_insertions
#print axioms PolymerGas.Point.shift_insertions

#check PolymerGas.Point.face_le_one
#print PolymerGas.Point.face_le_one
#print axioms PolymerGas.Point.face_le_one

#check PolymerGas.Point.face_static
#print PolymerGas.Point.face_static
#print axioms PolymerGas.Point.face_static

#check PolymerGas.Point.no_drift
#print PolymerGas.Point.no_drift
#print axioms PolymerGas.Point.no_drift

#check PolymerGas.Point.fiber_sum
#print PolymerGas.Point.fiber_sum
#print axioms PolymerGas.Point.fiber_sum

#check PolymerGas.Point.fiber_vanish
#print PolymerGas.Point.fiber_vanish
#print axioms PolymerGas.Point.fiber_vanish

#check PolymerGas.Point.fiber_filling
#print PolymerGas.Point.fiber_filling
#print axioms PolymerGas.Point.fiber_filling

#check PolymerGas.Point.syndrome_sum
#print PolymerGas.Point.syndrome_sum
#print axioms PolymerGas.Point.syndrome_sum

#check PolymerGas.Point.fiber_empty
#print PolymerGas.Point.fiber_empty
#print axioms PolymerGas.Point.fiber_empty

#check PolymerGas.Point.shift_layer
#print PolymerGas.Point.shift_layer
#print axioms PolymerGas.Point.shift_layer

#check PolymerGas.Point.layer_sum
#print PolymerGas.Point.layer_sum
#print axioms PolymerGas.Point.layer_sum

#check PolymerGas.Point.clock_layer
#print PolymerGas.Point.clock_layer
#print axioms PolymerGas.Point.clock_layer

#check PolymerGas.Point.point_factor_ne
#print PolymerGas.Point.point_factor_ne
#print axioms PolymerGas.Point.point_factor_ne

#check PolymerGas.Point.normalized_trace
#print PolymerGas.Point.normalized_trace
#print axioms PolymerGas.Point.normalized_trace

#check PolymerGas.Point.phase_norm
#print PolymerGas.Point.phase_norm
#print axioms PolymerGas.Point.phase_norm

#check PolymerGas.Point.path_iff
#print PolymerGas.Point.path_iff
#print axioms PolymerGas.Point.path_iff

#check PolymerGas.Point.path_sum
#print PolymerGas.Point.path_sum
#print axioms PolymerGas.Point.path_sum

#check PolymerGas.Point.syndrome_step
#print PolymerGas.Point.syndrome_step
#print axioms PolymerGas.Point.syndrome_step

#check PolymerGas.Point.path_factor
#print PolymerGas.Point.path_factor
#print axioms PolymerGas.Point.path_factor

#check PolymerGas.Point.ordering_norm
#print PolymerGas.Point.ordering_norm
#print axioms PolymerGas.Point.ordering_norm

#check PolymerGas.Point.by_edge
#print PolymerGas.Point.by_edge
#print axioms PolymerGas.Point.by_edge

#check PolymerGas.Point.by_face
#print PolymerGas.Point.by_face
#print axioms PolymerGas.Point.by_face

#check PolymerGas.Point.by_vertex
#print PolymerGas.Point.by_vertex
#print axioms PolymerGas.Point.by_vertex

#check PolymerGas.Point.product_ratio
#print PolymerGas.Point.product_ratio
#print axioms PolymerGas.Point.product_ratio

#check PolymerGas.Point.ratio_range
#print PolymerGas.Point.ratio_range
#print axioms PolymerGas.Point.ratio_range

#check PolymerGas.Point.ratio_mono
#print PolymerGas.Point.ratio_mono
#print axioms PolymerGas.Point.ratio_mono

#check PolymerGas.Point.weighted_star
#print PolymerGas.Point.weighted_star
#print axioms PolymerGas.Point.weighted_star

#check PolymerGas.Point.star_character
#print PolymerGas.Point.star_character
#print axioms PolymerGas.Point.star_character

#check PolymerGas.Point.star_total
#print PolymerGas.Point.star_total
#print axioms PolymerGas.Point.star_total

#check PolymerGas.Point.star_mesh
#print PolymerGas.Point.star_mesh
#print axioms PolymerGas.Point.star_mesh

#check PolymerGas.Point.star_complex
#print PolymerGas.Point.star_complex
#print axioms PolymerGas.Point.star_complex

#check PolymerGas.Point.star_nonneg
#print PolymerGas.Point.star_nonneg
#print axioms PolymerGas.Point.star_nonneg

#check PolymerGas.Point.star_norm
#print PolymerGas.Point.star_norm
#print axioms PolymerGas.Point.star_norm

#check PolymerGas.Point.base_pos
#print PolymerGas.Point.base_pos
#print axioms PolymerGas.Point.base_pos

#check PolymerGas.Point.star_ratio
#print PolymerGas.Point.star_ratio
#print axioms PolymerGas.Point.star_ratio

#check PolymerGas.Point.path_syndromes
#print PolymerGas.Point.path_syndromes
#print axioms PolymerGas.Point.path_syndromes

#check PolymerGas.Point.point_trace
#print PolymerGas.Point.point_trace
#print axioms PolymerGas.Point.point_trace

#check PolymerGas.Point.point_phase
#print PolymerGas.Point.point_phase
#print axioms PolymerGas.Point.point_phase

#check PolymerGas.Point.point_obstruction
#print PolymerGas.Point.point_obstruction
#print axioms PolymerGas.Point.point_obstruction

#check PolymerGas.Point.accumulated
#print PolymerGas.Point.accumulated
#print axioms PolymerGas.Point.accumulated

#check PolymerGas.Point.path_trace
#print PolymerGas.Point.path_trace
#print axioms PolymerGas.Point.path_trace

open Quantum ZMod Matrix

example (t J : ℝ) (l : ZMod 4) :
    starMass (fun _ : ZMod 1 => (↑(t/1 : ℝ) : ℂ)) J l = Vperp t J l := by
  simpa only [Nat.cast_one] using star_mesh 1 t J l

example (β J : ℝ) (hb : 0 ≤ β) (hj : 0 ≤ J) :
    starNorm 2 β J (0 : ZMod 4) / starBase 4 β J = 1 := by
  simpa using star_ratio 2 hb hj (0 : ZMod 4)

example (β J : ℝ) (hb : 0 ≤ β) (hj : 0 ≤ J) :
    starNorm 7 β J (2 : ZMod 4) / starBase 4 β J = ratio 4 β J := by
  rw [star_ratio 7 hb hj,if_neg (by decide)]

example (J : ℝ) : ratio 4 0 J = 0 := by simp [ratio]

example (β J : ℝ) (hb : 0 ≤ β) (hj : 0 ≤ J) :
    ratio 4 β J < 1 := (ratio_range hb hj).2

example (t : ℂ) (g : ZMod 4 → ℂ) :
    amplitude t g (some 0) = Gas.coeff (Vpar t g) 0 - 1 := by simp [amplitude,delta]

example (t : ℂ) (g : ZMod 4 → ℂ) :
    amplitude t g none = 1 ∧ power (some (0 : ZMod 4)) = power (none : Insertion 4) :=
  ⟨rfl,rfl⟩

example (β : ℝ) (hb : 0 ≤ β) :
    (∑ u ∈ Finset.univ.erase (emptyHistory (Slots 1) 4), ‖edgeWeight β 0 0 u‖) = 0 := by
  have hh := active_edge (M := 1) (N := 4) β 0 0 (s := 0) hb rfl rfl (by simp)
  exact le_antisymm (by simpa using hh) (by positivity)

example (β K : ℝ) :
    ‖faceWeight (M := 1) β K (2 : ZMod 4) 0‖ = Real.exp (-β * K) :=
  face_static β K (by decide)

example (X : Cellular (ZMod 4)) (σ : X.Col ((0:ℤ)+1+1))
    (ξ ν : X.Col ((0:ℤ)+1)) (l : X.Col 0) (h : ξ ≠ X.d 0 l) :
    fiberTrace X 0 σ ξ ν l = 0 :=
  fiber_vanish X 0 σ ξ ν l (.inl (sub_ne_zero.mpr h))

example (X : Cellular (ZMod 4)) (σ : X.Col ((0:ℤ)+1+1))
    (hσ : σ ∈ LinearMap.range (X.d ((0:ℤ)+1))) :
    fiberTrace X 0 σ 0 0 0 = 1 := by
  rw [fiber_filling X 0 σ 0 0 0 hσ (by simp) 0 (by simp),dotProduct_zero,AddChar.map_zero_eq_one]

example (X : Cellular (ZMod 4)) (u : ZMod 1 → Layer X) :
    (∑ i, shifts X u i) = xi X u - X.d 0 (charge X u) := accumulated X u

example (s : ZMod 1 → ZMod 4) (d : ZMod 1 → ZMod 4)
    (h : ∀ i, s i - s (i+1) = d i) : d 0 = 0 := by
  have hh := h 0
  rw [show (0:ZMod 1) + 1 = 0 by decide,sub_self] at hh
  exact hh.symm

end
