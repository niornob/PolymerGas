import PolymerGas

open PolymerGas PolymerGas.Cubical
open scoped Classical

/- Coordinates -/
#print Cubical.Directions
#print Cubical.embed
#print Cubical.restrict
#check Cubical.restrict_embed
#print Cubical.restrict_embed
#print axioms Cubical.restrict_embed
#print Cubical.tile
#check Cubical.tile_injective
#print Cubical.tile_injective
#print axioms Cubical.tile_injective
#check Cubical.face_tile
#print Cubical.face_tile
#print axioms Cubical.face_tile
#print Cubical.probe
#check Cubical.probe_closed
#print Cubical.probe_closed
#print axioms Cubical.probe_closed
#print Cubical.sheet
#check Cubical.sheet_sum
#print Cubical.sheet_sum
#print axioms Cubical.sheet_sum
#check Cubical.sheet_cycle
#print Cubical.sheet_cycle
#print axioms Cubical.sheet_cycle
#check Cubical.probe_sheet
#print Cubical.probe_sheet
#print axioms Cubical.probe_sheet

/- Evaluation -/
#print Cubical.evaluate
#check Cubical.evaluate_proj
#print Cubical.evaluate_proj
#print axioms Cubical.evaluate_proj

/- Periods -/
#print Cubical.homology
#print Cubical.generator
#print Cubical.period
#check Cubical.period_generator
#print Cubical.period_generator
#print axioms Cubical.period_generator
#print Cubical.periods
#print Cubical.realize
#check Cubical.period_realize
#print Cubical.period_realize
#print axioms Cubical.period_realize
#check Cubical.periods_realize
#print Cubical.periods_realize
#print axioms Cubical.periods_realize
#check Cubical.realize_injective
#print Cubical.realize_injective
#print axioms Cubical.realize_injective

/- Arc -/
#print Cubical.arc
#check Cubical.full_arc
#print Cubical.full_arc
#print axioms Cubical.full_arc
#check Cubical.arc_step
#print Cubical.arc_step
#print axioms Cubical.arc_step
#check Cubical.arc_diff
#print Cubical.arc_diff
#print axioms Cubical.arc_diff

/- Slicing -/
#check Cubical.diff_add
#print Cubical.diff_add
#print axioms Cubical.diff_add
#check Cubical.diff_sum
#print Cubical.diff_sum
#print axioms Cubical.diff_sum
#check Cubical.diff_parity
#print Cubical.diff_parity
#print axioms Cubical.diff_parity
#print Cubical.slice
#print Cubical.slab
#check Cubical.slice_closed
#print Cubical.slice_closed
#print axioms Cubical.slice_closed
#check Cubical.slab_diff
#print Cubical.slab_diff
#print axioms Cubical.slab_diff
#print Cubical.slabSum
#check Cubical.slab_closed
#print Cubical.slab_closed
#print axioms Cubical.slab_closed

/- Seam -/
#print Cubical.onSeam
#check Cubical.onSeam_prism
#print Cubical.onSeam_prism
#print axioms Cubical.onSeam_prism
#print Cubical.dropAxes
#check Cubical.drop_axes
#print Cubical.drop_axes
#print axioms Cubical.drop_axes
#print Cubical.combine
#check Cubical.combine_axes
#print Cubical.combine_axes
#print axioms Cubical.combine_axes
#print Cubical.assemble
#check Cubical.assemble_prism
#print Cubical.assemble_prism
#print axioms Cubical.assemble_prism
#check Cubical.prism_cases
#print Cubical.prism_cases
#print axioms Cubical.prism_cases

/- Primitive -/
#print Cubical.primitive
#check Cubical.primitive_diff
#print Cubical.primitive_diff
#print axioms Cubical.primitive_diff
#check Cubical.primitive_step
#print Cubical.primitive_step
#print axioms Cubical.primitive_step

/- Normal -/
#print Cubical.normal
#check Cubical.normal_horizontal
#print Cubical.normal_horizontal
#print axioms Cubical.normal_horizontal
#check Cubical.normal_vertical
#print Cubical.normal_vertical
#print axioms Cubical.normal_vertical
#print Cubical.correction
#check Cubical.correction_horizontal
#print Cubical.correction_horizontal
#print axioms Cubical.correction_horizontal
#check Cubical.correction_vertical
#print Cubical.correction_vertical
#print axioms Cubical.correction_vertical
#check Cubical.normal_form
#print Cubical.normal_form
#print axioms Cubical.normal_form

/- Decompose -/
#print Cubical.extend
#check Cubical.extend_cell
#print Cubical.extend_cell
#print axioms Cubical.extend_cell
#check Cubical.extend_closed
#print Cubical.extend_closed
#print axioms Cubical.extend_closed
#check Cubical.seam_restrict
#print Cubical.seam_restrict
#print axioms Cubical.seam_restrict
#check Cubical.normal_expansion
#print Cubical.normal_expansion
#print axioms Cubical.normal_expansion
#check Cubical.cocycle_expansion
#print Cubical.cocycle_expansion
#print axioms Cubical.cocycle_expansion
#check Cubical.vanishes
#print Cubical.vanishes
#print axioms Cubical.vanishes

/- Homology -/
#check Cubical.periods_zero
#print Cubical.periods_zero
#print axioms Cubical.periods_zero
#check Cubical.periods_injective
#print Cubical.periods_injective
#print axioms Cubical.periods_injective
#check Cubical.realize_periods
#print Cubical.realize_periods
#print axioms Cubical.realize_periods
#print Cubical.coordinateEquiv
#check Cubical.period_const
#print Cubical.period_const
#print axioms Cubical.period_const
#check Cubical.generator_translate
#print Cubical.generator_translate
#print axioms Cubical.generator_translate
#check Cubical.direction_count
#print Cubical.direction_count
#print axioms Cubical.direction_count
#check Cubical.homology_card
#print Cubical.homology_card
#print axioms Cubical.homology_card

/- FiberBound -/
#check Cubical.fiber_bound
#print Cubical.fiber_bound
#print axioms Cubical.fiber_bound
#check Cubical.same_on_circle
#print Cubical.same_on_circle
#print axioms Cubical.same_on_circle

/- Winding -/
#check Cubical.projected_coefficient
#print Cubical.projected_coefficient
#print axioms Cubical.projected_coefficient
#check Cubical.winding_projection
#print Cubical.winding_projection
#print axioms Cubical.winding_projection
#check Cubical.winding_support
#print Cubical.winding_support
#print axioms Cubical.winding_support

/- Intersection -/
#print Cubical.dualSheet
#check Cubical.dualSheet_at
#print Cubical.dualSheet_at
#print axioms Cubical.dualSheet_at
#check Cubical.dualSheet_cycle
#print Cubical.dualSheet_cycle
#print axioms Cubical.dualSheet_cycle
#check Cubical.dual_intersection
#print Cubical.dual_intersection
#print axioms Cubical.dual_intersection
#check Cubical.sheet_tile
#print Cubical.sheet_tile
#print axioms Cubical.sheet_tile
#check Cubical.sheet_mem
#print Cubical.sheet_mem
#print axioms Cubical.sheet_mem
#check Cubical.sheet_card
#print Cubical.sheet_card
#print axioms Cubical.sheet_card
#check Cubical.unique_crossing
#print Cubical.unique_crossing
#print axioms Cubical.unique_crossing

/- DualWinding -/
#check Cubical.sheet_coefficients
#print Cubical.sheet_coefficients
#print axioms Cubical.sheet_coefficients
#check Cubical.dual_detection
#print Cubical.dual_detection
#print axioms Cubical.dual_detection
#check Cubical.dual_winding_support
#print Cubical.dual_winding_support
#print axioms Cubical.dual_winding_support

/- Translates -/
#check Cubical.sheet_filling
#print Cubical.sheet_filling
#print axioms Cubical.sheet_filling
#check Cubical.dualSheet_filling
#print Cubical.dualSheet_filling
#print axioms Cubical.dualSheet_filling
#check Cubical.generator_ne
#print Cubical.generator_ne
#print axioms Cubical.generator_ne
#check Cubical.dualSheet_not_boundary
#print Cubical.dualSheet_not_boundary
#print axioms Cubical.dualSheet_not_boundary
#check Cubical.dualSheet_card
#print Cubical.dualSheet_card
#print axioms Cubical.dualSheet_card

/- Code -/
#check Cubical.shift_at
#print Cubical.shift_at
#print axioms Cubical.shift_at
#check Cubical.plaquette_at
#print Cubical.plaquette_at
#print axioms Cubical.plaquette_at
#check Cubical.code_iff
#print Cubical.code_iff
#print axioms Cubical.code_iff

/- Labels -/
#print Cubical.readout
#print Cubical.representative
#check Cubical.representative_closed
#print Cubical.representative_closed
#print axioms Cubical.representative_closed
#check Cubical.readout_representative
#print Cubical.readout_representative
#print axioms Cubical.readout_representative
#check Cubical.readout_add
#print Cubical.readout_add
#print axioms Cubical.readout_add
#check Cubical.flat_rep
#print Cubical.flat_rep
#print axioms Cubical.flat_rep

/- Degeneracy -/
#print Cubical.Labels
#print Cubical.encode
#check Cubical.encode_mem
#print Cubical.encode_mem
#print axioms Cubical.encode_mem
#print Cubical.codeEquiv
#check Cubical.code_dimension
#print Cubical.code_dimension
#print axioms Cubical.code_dimension

/- The cochain degree in the presentation is p+1. These examples include
degree zero, top degree, an empty degree and a composite coefficient ring. -/
example : Nat.card (homology (ZMod 4) 0 1 (-1)) = 4 := homology_card 4 0 1 0
example : Nat.card (homology (ZMod 4) 3 2 (-1)) = 4 := homology_card 4 3 2 0
example : Nat.card (homology (ZMod 4) 3 1 0) = 64 := homology_card 4 3 1 1
example : Nat.card (homology (ZMod 4) 3 2 2) = 4 := homology_card 4 3 2 3
example : Nat.card (homology (ZMod 4) 3 2 3) = 1 := homology_card 4 3 2 4
example : Module.finrank ℂ (Quantum.code (torus (ZMod 4) 3 2) 1) = 64 :=
  code_dimension 4 3 2 1
example : Module.finrank ℂ (Quantum.code (torus (ZMod 2) 2 1) 0) = 4 :=
  code_dimension 2 2 1 0

local instance : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩

private def xy : Directions 3 ((1 : ℤ)+1) := ⟨{0,1}, by decide⟩
private def baseZ : Vertex 3 2 := ![0,0,1]
private def xyPoint : xy.val → ZMod 2 := fun i => if i.val = 0 then 1 else 0
private def xyBase (x y : ZMod 2) : Cell 3 2 ((1 : ℤ)+1) :=
  ⟨(![x,y,1],xy.val), xy.property⟩

example : Cubical.tile xy baseZ xyPoint = xyBase 1 0 := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i <;> decide

private theorem xy_member (x y : ZMod 2) :
    sheet (ZMod 4) xy baseZ (xyBase x y) = 1 := by
  let t : xy.val → ZMod 2 := fun i => if i.val = 0 then x else y
  have he : xyBase x y = Cubical.tile xy baseZ t := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i <;> simp [xyBase, Cubical.tile, embed, t, xy, baseZ]
  rw [he, sheet_tile]

example : sheet (ZMod 4) xy baseZ (xyBase 0 0) = 1 ∧
    sheet (ZMod 4) xy baseZ (xyBase 0 1) = 1 ∧
    sheet (ZMod 4) xy baseZ (xyBase 1 0) = 1 ∧
    sheet (ZMod 4) xy baseZ (xyBase 1 1) = 1 :=
  ⟨xy_member 0 0, xy_member 0 1, xy_member 1 0, xy_member 1 1⟩

example : (Finset.univ.filter (fun a => sheet (ZMod 4) xy baseZ a ≠ 0)).card = 4 :=
  sheet_card (ZMod 4) xy baseZ

example : (torus (ZMod 4) 3 2).boundary 1 (sheet (ZMod 4) xy baseZ) = 0 :=
  sheet_cycle (ZMod 4) xy baseZ

example : (dual (ZMod 4) 3 2).intersection (1+1)
    (dualSheet (ZMod 4) xy xyPoint) (sheet (ZMod 4) xy baseZ) = 1 :=
  (dual_intersection (ZMod 4) xy xy xyPoint baseZ).trans (if_pos rfl)

example : ∃! a : Cell 3 2 (1+1), sheet (ZMod 4) xy baseZ a ≠ 0 ∧
    dualSheet (ZMod 4) xy xyPoint (pairing 3 2 (1+1) a) ≠ 0 :=
  unique_crossing (ZMod 4) xy xyPoint baseZ

example : (Finset.univ.filter (fun a => dualSheet (ZMod 4) xy xyPoint a ≠ 0)).card = 2 :=
  dualSheet_card (ZMod 4) xy xyPoint

example : (Finset.univ.filter (fun a => sheet (ZMod 4) xy (0 : Vertex 3 1) a ≠ 0)).card = 1 :=
  sheet_card (ZMod 4) xy 0

example : (torus (ZMod 4) 3 1).boundary 1 (sheet (ZMod 4) xy 0) = 0 :=
  sheet_cycle (ZMod 4) xy 0

private def sample (i : ZMod 3) : ZMod 4 := if i = 0 then 1 else if i = 1 then 3 else 2
example : arc sample 0 = 0 ∧ arc sample 1 = 1 ∧ arc sample 2 = 0 := by decide
example : arc sample (2+1) - arc sample 2 = 0 := by decide
example (g : ZMod 1 → ZMod 4) : arc g (0+1) - arc g 0 = 0 := by
  rw [Subsingleton.elim (0+1 : ZMod 1) 0, sub_self]
