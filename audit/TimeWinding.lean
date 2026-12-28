import PolymerGas

open PolymerGas PolymerGas.Cubical PolymerGas.Spacetime PolymerGas.Duality

/- Geometry/CyclicSum -/
#check PolymerGas.Spacetime.endpoint_sum
#print PolymerGas.Spacetime.endpoint_sum
#print axioms PolymerGas.Spacetime.endpoint_sum
#check PolymerGas.Spacetime.sum_back
#print PolymerGas.Spacetime.sum_back
#print axioms PolymerGas.Spacetime.sum_back

/- Geometry/SignedEntries -/
#check PolymerGas.Spacetime.bd_hh
#print PolymerGas.Spacetime.bd_hh
#print axioms PolymerGas.Spacetime.bd_hh
#check PolymerGas.Spacetime.bd_vh
#print PolymerGas.Spacetime.bd_vh
#print axioms PolymerGas.Spacetime.bd_vh
#check PolymerGas.Spacetime.bd_vv
#print PolymerGas.Spacetime.bd_vv
#print axioms PolymerGas.Spacetime.bd_vv
#check PolymerGas.Spacetime.bd_hv
#print PolymerGas.Spacetime.bd_hv
#print axioms PolymerGas.Spacetime.bd_hv

/- Geometry/HomLift -/
#check PolymerGas.Presentation.proj_surj
#print PolymerGas.Presentation.proj_surj
#print axioms PolymerGas.Presentation.proj_surj
#check PolymerGas.Presentation.proj_eq
#print PolymerGas.Presentation.proj_eq
#print axioms PolymerGas.Presentation.proj_eq
#print PolymerGas.Presentation.descend
#check PolymerGas.Presentation.descend_proj
#print PolymerGas.Presentation.descend_proj
#print axioms PolymerGas.Presentation.descend_proj

/- Geometry/Prefix -/
#print PolymerGas.Spacetime.partialSum
#check PolymerGas.Spacetime.partial_step
#print PolymerGas.Spacetime.partial_step
#print axioms PolymerGas.Spacetime.partial_step
#check PolymerGas.Spacetime.partial_back
#print PolymerGas.Spacetime.partial_back
#print axioms PolymerGas.Spacetime.partial_back
#check PolymerGas.Spacetime.partial_map
#print PolymerGas.Spacetime.partial_map
#print axioms PolymerGas.Spacetime.partial_map
#check PolymerGas.Spacetime.partial_smul
#print PolymerGas.Spacetime.partial_smul
#print axioms PolymerGas.Spacetime.partial_smul

/- Geometry/SliceBoundary -/
#check PolymerGas.Spacetime.boundary_hor
#print PolymerGas.Spacetime.boundary_hor
#print axioms PolymerGas.Spacetime.boundary_hor
#check PolymerGas.Spacetime.boundary_vert
#print PolymerGas.Spacetime.boundary_vert
#print axioms PolymerGas.Spacetime.boundary_vert
#print PolymerGas.Spacetime.collapse
#check PolymerGas.Spacetime.collapse_boundary
#print PolymerGas.Spacetime.collapse_boundary
#print axioms PolymerGas.Spacetime.collapse_boundary
#check PolymerGas.Spacetime.cycle_hor
#print PolymerGas.Spacetime.cycle_hor
#print axioms PolymerGas.Spacetime.cycle_hor
#check PolymerGas.Spacetime.cycle_vert
#print PolymerGas.Spacetime.cycle_vert
#print axioms PolymerGas.Spacetime.cycle_vert
#check PolymerGas.Spacetime.cycle_collapse
#print PolymerGas.Spacetime.cycle_collapse
#print axioms PolymerGas.Spacetime.cycle_collapse

/- Geometry/JoinChain -/
#check PolymerGas.Spacetime.col_ext
#print PolymerGas.Spacetime.col_ext
#print axioms PolymerGas.Spacetime.col_ext
#print PolymerGas.Spacetime.joinChain
#check PolymerGas.Spacetime.join_hor
#print PolymerGas.Spacetime.join_hor
#print axioms PolymerGas.Spacetime.join_hor
#check PolymerGas.Spacetime.join_vert
#print PolymerGas.Spacetime.join_vert
#print axioms PolymerGas.Spacetime.join_vert
#check PolymerGas.Spacetime.join_zero
#print PolymerGas.Spacetime.join_zero
#print axioms PolymerGas.Spacetime.join_zero
#check PolymerGas.Spacetime.join_collapse
#print PolymerGas.Spacetime.join_collapse
#print axioms PolymerGas.Spacetime.join_collapse
#check PolymerGas.Spacetime.join_boundary
#print PolymerGas.Spacetime.join_boundary
#print axioms PolymerGas.Spacetime.join_boundary

/- Geometry/Projection -/
#print PolymerGas.Spacetime.spatialCycle
#print PolymerGas.Spacetime.cutCycle
#print PolymerGas.Spacetime.spatialClass
#print PolymerGas.Spacetime.cutClass
#check PolymerGas.Spacetime.spatial_proj
#print PolymerGas.Spacetime.spatial_proj
#print axioms PolymerGas.Spacetime.spatial_proj
#check PolymerGas.Spacetime.cut_proj
#print PolymerGas.Spacetime.cut_proj
#print axioms PolymerGas.Spacetime.cut_proj

/- Geometry/Sweep -/
#print PolymerGas.Spacetime.swept
#print PolymerGas.Spacetime.sweep
#check PolymerGas.Spacetime.swept_boundary
#print PolymerGas.Spacetime.swept_boundary
#print axioms PolymerGas.Spacetime.swept_boundary
#check PolymerGas.Spacetime.swept_difference
#print PolymerGas.Spacetime.swept_difference
#print axioms PolymerGas.Spacetime.swept_difference
#check PolymerGas.Spacetime.sweep_boundary
#print PolymerGas.Spacetime.sweep_boundary
#print axioms PolymerGas.Spacetime.sweep_boundary

/- Geometry/Kunneth -/
#check PolymerGas.Spacetime.cut_independent
#print PolymerGas.Spacetime.cut_independent
#print axioms PolymerGas.Spacetime.cut_independent
#print PolymerGas.Spacetime.joinCycle
#check PolymerGas.Spacetime.winding_representative
#print PolymerGas.Spacetime.winding_representative
#print axioms PolymerGas.Spacetime.winding_representative
#print PolymerGas.Spacetime.windingMap
#check PolymerGas.Spacetime.winding_join
#print PolymerGas.Spacetime.winding_join
#print axioms PolymerGas.Spacetime.winding_join
#check PolymerGas.Spacetime.winding_zero
#print PolymerGas.Spacetime.winding_zero
#print axioms PolymerGas.Spacetime.winding_zero
#check PolymerGas.Spacetime.winding_bijective
#print PolymerGas.Spacetime.winding_bijective
#print axioms PolymerGas.Spacetime.winding_bijective
#print PolymerGas.Spacetime.kunneth
#check PolymerGas.Spacetime.kunneth_proj
#print PolymerGas.Spacetime.kunneth_proj
#print axioms PolymerGas.Spacetime.kunneth_proj

/- Duality/ProductPair -/
#print PolymerGas.Duality.productPair
#check PolymerGas.Duality.productPair_field
#print PolymerGas.Duality.productPair_field
#print axioms PolymerGas.Duality.productPair_field
#check PolymerGas.Duality.productPair_flux
#print PolymerGas.Duality.productPair_flux
#print axioms PolymerGas.Duality.productPair_flux
#check PolymerGas.Duality.signed_endpoint
#print PolymerGas.Duality.signed_endpoint
#print axioms PolymerGas.Duality.signed_endpoint
#check PolymerGas.Duality.product_transpose
#print PolymerGas.Duality.product_transpose
#print axioms PolymerGas.Duality.product_transpose

/- Duality/ProductChains -/
#print PolymerGas.Duality.pushDual
#check PolymerGas.Duality.pushDual_apply
#print PolymerGas.Duality.pushDual_apply
#print axioms PolymerGas.Duality.pushDual_apply
#check PolymerGas.Duality.push_boundary
#print PolymerGas.Duality.push_boundary
#print axioms PolymerGas.Duality.push_boundary
#check PolymerGas.Duality.push_cycle_iff
#print PolymerGas.Duality.push_cycle_iff
#print axioms PolymerGas.Duality.push_cycle_iff
#print PolymerGas.Duality.pushCycles
#check PolymerGas.Duality.push_filling
#print PolymerGas.Duality.push_filling
#print axioms PolymerGas.Duality.push_filling

/- Duality/DualWinding -/
#print PolymerGas.Presentation.induced
#check PolymerGas.Presentation.induced_proj
#print PolymerGas.Presentation.induced_proj
#print axioms PolymerGas.Presentation.induced_proj
#check PolymerGas.Presentation.induced_bijective
#print PolymerGas.Presentation.induced_bijective
#print axioms PolymerGas.Presentation.induced_bijective
#print PolymerGas.Presentation.inducedEquiv
#print PolymerGas.Duality.dualProductEquiv
#print PolymerGas.Duality.dualKunneth
#check PolymerGas.Duality.dualKunneth_proj
#print PolymerGas.Duality.dualKunneth_proj
#print axioms PolymerGas.Duality.dualKunneth_proj
#check PolymerGas.Duality.dual_cut_independent
#print PolymerGas.Duality.dual_cut_independent
#print axioms PolymerGas.Duality.dual_cut_independent

/- Duality/ReverseTime -/
#print PolymerGas.Duality.reflectTime
#check PolymerGas.Duality.reflect_hor
#print PolymerGas.Duality.reflect_hor
#print axioms PolymerGas.Duality.reflect_hor
#check PolymerGas.Duality.reflect_vert
#print PolymerGas.Duality.reflect_vert
#print axioms PolymerGas.Duality.reflect_vert
#check PolymerGas.Duality.reflect_twice
#print PolymerGas.Duality.reflect_twice
#print axioms PolymerGas.Duality.reflect_twice
#print PolymerGas.Duality.timeReflection
#print PolymerGas.Duality.alignTime
#check PolymerGas.Duality.reflect_boundary
#print PolymerGas.Duality.reflect_boundary
#print axioms PolymerGas.Duality.reflect_boundary
#check PolymerGas.Duality.align_boundary
#print PolymerGas.Duality.align_boundary
#print axioms PolymerGas.Duality.align_boundary

/- Duality/Alignment -/
#print PolymerGas.Duality.aligned
#check PolymerGas.Duality.aligned_boundary
#print PolymerGas.Duality.aligned_boundary
#print axioms PolymerGas.Duality.aligned_boundary
#check PolymerGas.Duality.aligned_horizontal
#print PolymerGas.Duality.aligned_horizontal
#print axioms PolymerGas.Duality.aligned_horizontal
#check PolymerGas.Duality.aligned_vertical
#print PolymerGas.Duality.aligned_vertical
#print axioms PolymerGas.Duality.aligned_vertical

/- Duality/Addresses -/
#print PolymerGas.Duality.alignedCell
#check PolymerGas.Duality.aligned_ne
#print PolymerGas.Duality.aligned_ne
#print axioms PolymerGas.Duality.aligned_ne
#check PolymerGas.Duality.aligned_block
#print PolymerGas.Duality.aligned_block
#print axioms PolymerGas.Duality.aligned_block
#print PolymerGas.Duality.pairedContact
#check PolymerGas.Duality.aligned_connected
#print PolymerGas.Duality.aligned_connected
#print axioms PolymerGas.Duality.aligned_connected
#check PolymerGas.Duality.paired_support
#print PolymerGas.Duality.paired_support
#print axioms PolymerGas.Duality.paired_support

/- Duality/PairedFilling -/
#print PolymerGas.Duality.pairedSize
#check PolymerGas.Duality.paired_filling
#print PolymerGas.Duality.paired_filling
#print axioms PolymerGas.Duality.paired_filling

/- Gas/Winding -/
#print PolymerGas.Gas.electricWinding
#check PolymerGas.Gas.electric_winding_iff
#print PolymerGas.Gas.electric_winding_iff
#print axioms PolymerGas.Gas.electric_winding_iff
#check PolymerGas.Gas.electric_cut
#print PolymerGas.Gas.electric_cut
#print axioms PolymerGas.Gas.electric_cut
#print PolymerGas.Gas.magneticWinding
#check PolymerGas.Gas.magnetic_winding_iff
#print PolymerGas.Gas.magnetic_winding_iff
#print axioms PolymerGas.Gas.magnetic_winding_iff
#check PolymerGas.Gas.magnetic_cut
#print PolymerGas.Gas.magnetic_cut
#print axioms PolymerGas.Gas.magnetic_cut
#check PolymerGas.Gas.winding_sectors
#print PolymerGas.Gas.winding_sectors
#print axioms PolymerGas.Gas.winding_sectors

/- Cubical/ProductWeight -/
#print PolymerGas.Cubical.mass
#check PolymerGas.Cubical.mass_card
#print PolymerGas.Cubical.mass_card
#print axioms PolymerGas.Cubical.mass_card
#check PolymerGas.Cubical.mass_split
#print PolymerGas.Cubical.mass_split
#print axioms PolymerGas.Cubical.mass_split
#check PolymerGas.Cubical.mass_collapse
#print PolymerGas.Cubical.mass_collapse
#print axioms PolymerGas.Cubical.mass_collapse
#print PolymerGas.Cubical.torusTime
#check PolymerGas.Cubical.spatial_mass
#print PolymerGas.Cubical.spatial_mass
#print axioms PolymerGas.Cubical.spatial_mass
#check PolymerGas.Cubical.thermal_mass
#print PolymerGas.Cubical.thermal_mass
#print axioms PolymerGas.Cubical.thermal_mass
#check PolymerGas.Cubical.winding_mass
#print PolymerGas.Cubical.winding_mass
#print axioms PolymerGas.Cubical.winding_mass
#check PolymerGas.Cubical.mixed_mass
#print PolymerGas.Cubical.mixed_mass
#print axioms PolymerGas.Cubical.mixed_mass

/- Cubical/SharpProduct -/
#check PolymerGas.Cubical.mass_zero
#print PolymerGas.Cubical.mass_zero
#print axioms PolymerGas.Cubical.mass_zero
#check PolymerGas.Cubical.mass_join
#print PolymerGas.Cubical.mass_join
#print axioms PolymerGas.Cubical.mass_join
#check PolymerGas.Cubical.sheet_witness
#print PolymerGas.Cubical.sheet_witness
#print axioms PolymerGas.Cubical.sheet_witness
#check PolymerGas.Cubical.product_minimum
#print PolymerGas.Cubical.product_minimum
#print axioms PolymerGas.Cubical.product_minimum
#check PolymerGas.Cubical.shortest_loop
#print PolymerGas.Cubical.shortest_loop
#print axioms PolymerGas.Cubical.shortest_loop

/- Cubical/ProductSigns -/
#print PolymerGas.Cubical.removeSigns
#check PolymerGas.Cubical.signs_boundary
#print PolymerGas.Cubical.signs_boundary
#print axioms PolymerGas.Cubical.signs_boundary
#check PolymerGas.Cubical.signs_mass
#print PolymerGas.Cubical.signs_mass
#print axioms PolymerGas.Cubical.signs_mass
#print PolymerGas.Cubical.timeSigns
#check PolymerGas.Cubical.timeSigns_boundary
#print PolymerGas.Cubical.timeSigns_boundary
#print axioms PolymerGas.Cubical.timeSigns_boundary
#check PolymerGas.Cubical.timeSigns_mass
#print PolymerGas.Cubical.timeSigns_mass
#print axioms PolymerGas.Cubical.timeSigns_mass

/- Cubical/DualMinimum -/
#print PolymerGas.Cubical.windingSizes
#check PolymerGas.Cubical.mem_windingSizes
#print PolymerGas.Cubical.mem_windingSizes
#print axioms PolymerGas.Cubical.mem_windingSizes
#check PolymerGas.Cubical.same_winding_sizes
#print PolymerGas.Cubical.same_winding_sizes
#print axioms PolymerGas.Cubical.same_winding_sizes
#check PolymerGas.Cubical.dual_shortest_loop
#print PolymerGas.Cubical.dual_shortest_loop
#print axioms PolymerGas.Cubical.dual_shortest_loop

#check Duality.physical_entry
#print Duality.physical_entry
#print axioms Duality.physical_entry

private def vals (i : ZMod 3) : ZMod 4 := if i = 0 then 1 else if i = 1 then 3 else 2
example : partialSum vals 0 = 1 ∧ partialSum vals 1 = 0 ∧ partialSum vals 2 = 2 := by decide
example : partialSum vals 0 - partialSum vals (0-1) = 3 ∧
    partialSum vals 1 - partialSum vals (1-1) = 3 ∧
    partialSum vals 2 - partialSum vals (2-1) = 2 := by decide
example (f : ZMod 1 → ZMod 4) : partialSum f 0 - partialSum f (0-1) = 0 := by
  rw [Subsingleton.elim (0-1 : ZMod 1) 0,sub_self]

private abbrev X := torus (ZMod 4) 2 5
private abbrev Y := dual (ZMod 4) 2 5

example (a : (X.presentation (-1+1)).Cycle) (b : (X.presentation (-1)).Cycle) :
    kunneth X (-1) (2 : ZMod 3)
      (((Spacetime.product X 3).presentation (-1)).proj (joinCycle X (-1) 3 a b)) =
        ((X.presentation (-1+1)).proj a,(X.presentation (-1)).proj b) :=
  winding_join X (-1) 2 a b

example : cutClass X (-1) (0 : ZMod 3) = cutClass X (-1) 2 := cut_independent X (-1) 0 2

example : IsLeast (windingSizes X 3 (-1)) 3 := by
  letI : Nontrivial (ZMod 4) := ⟨⟨0,1,by decide⟩⟩
  exact shortest_loop 4 5 3

example : IsLeast (windingSizes (dualGrid (ZMod 4) 2 5) 1 (-1)) 1 := by
  letI : Nontrivial (ZMod 4) := ⟨⟨0,1,by decide⟩⟩
  exact dual_shortest_loop 4 5 1

example : IsLeast (windingSizes (dualGrid (ZMod 4) 2 5) 7 (-1)) 5 := by
  letI : Nontrivial (ZMod 4) := ⟨⟨0,1,by decide⟩⟩
  exact dual_shortest_loop 4 5 7

#check dualKunneth Y 2 1 (-1) (-1) (by decide) 0
#check Gas.winding_sectors (-1) Y 2 (-1) (by decide) (0 : ZMod 3) 2
#check aligned_vertical Y 2 3 1 0 (by decide)
#check aligned_vertical (dual (ZMod 4) 3 5) 3 3 1 1 (by decide)
#check paired_filling (dual (ZMod 4) 4 29) (orientedGrid (ZMod 4) 4 29)
  (TimeBlocks.balanced 10 4 (by decide)) 1 0 (by decide)
