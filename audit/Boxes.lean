import PolymerGas

open PolymerGas PolymerGas.Cubical
open scoped Classical

/- Offset -/
#check Cubical.offset_cast
#print Cubical.offset_cast
#print axioms Cubical.offset_cast
#check Cubical.offset_succ
#print Cubical.offset_succ
#print axioms Cubical.offset_succ
#check Cubical.offset_end
#print Cubical.offset_end
#print axioms Cubical.offset_end

/- Mask -/
#print Cubical.mask
#check Cubical.mask_apply
#print Cubical.mask_apply
#print axioms Cubical.mask_apply
#check Cubical.mask_zero
#print Cubical.mask_zero
#print axioms Cubical.mask_zero
#check Cubical.mask_dot
#print Cubical.mask_dot
#print axioms Cubical.mask_dot

/- NoVertices -/
#check Cubical.no_negative_cell
#print Cubical.no_negative_cell
#print axioms Cubical.no_negative_cell
#check Cubical.degree_zero_diff
#print Cubical.degree_zero_diff
#print axioms Cubical.degree_zero_diff
#check Cubical.vertex_diff
#print Cubical.vertex_diff
#print axioms Cubical.vertex_diff

/- Segment -/
#print Cubical.Segment
#print Cubical.Segment.vertex
#print Cubical.Segment.edge
#check Cubical.Segment.first
#print Cubical.Segment.first
#print axioms Cubical.Segment.first
#check Cubical.Segment.endpoints
#print Cubical.Segment.endpoints
#print axioms Cubical.Segment.endpoints
#check Cubical.Segment.before
#print Cubical.Segment.before
#print axioms Cubical.Segment.before
#print Cubical.pathSum
#check Cubical.path_gradient
#print Cubical.path_gradient
#print axioms Cubical.path_gradient
#check Cubical.path_step
#print Cubical.path_step
#print axioms Cubical.path_step
#check Cubical.path_edge
#print Cubical.path_edge
#print axioms Cubical.path_edge

/- Box -/
#print Cubical.Box
#print Cubical.Inside
#print Cubical.InBox
#check Cubical.Inside.faces
#print Cubical.Inside.faces
#print axioms Cubical.Inside.faces
#print Cubical.baseBox
#print Cubical.endAxis
#check Cubical.inside_prism
#print Cubical.inside_prism
#print axioms Cubical.inside_prism

/- Supported -/
#print Cubical.Supported
#print Cubical.LocalExact
#check Cubical.fill_of_orthogonal
#print Cubical.fill_of_orthogonal
#print axioms Cubical.fill_of_orthogonal
#check Cubical.supported_filling
#print Cubical.supported_filling
#print axioms Cubical.supported_filling

/- Contraction -/
#print Cubical.boxArc
#check Cubical.boxArc_diff
#print Cubical.boxArc_diff
#print axioms Cubical.boxArc_diff
#check Cubical.boxArc_step
#print Cubical.boxArc_step
#print axioms Cubical.boxArc_step
#check Cubical.box_contraction
#print Cubical.box_contraction
#print axioms Cubical.box_contraction

/- BoxFilling -/
#check Cubical.extend_closed_on
#print Cubical.extend_closed_on
#print axioms Cubical.extend_closed_on
#check Cubical.box_exact
#print Cubical.box_exact
#print axioms Cubical.box_exact
#check Cubical.box_filling
#print Cubical.box_filling
#print axioms Cubical.box_filling

/- Vertices -/
#check Cubical.constant_closed
#print Cubical.constant_closed
#print axioms Cubical.constant_closed
#check Cubical.box_constant
#print Cubical.box_constant
#print axioms Cubical.box_constant
#check Cubical.box_vertices
#print Cubical.box_vertices
#print axioms Cubical.box_vertices

/- Cylinder -/
#print Cubical.cylinder
#print Cubical.whole
#print Cubical.levels
#print Cubical.hor
#print Cubical.vert
#check Cubical.time_parity
#print Cubical.time_parity
#print axioms Cubical.time_parity
#check Cubical.closed_slab
#print Cubical.closed_slab
#print axioms Cubical.closed_slab
#check Cubical.circle_exact
#print Cubical.circle_exact
#print axioms Cubical.circle_exact

/- Interval -/
#print Cubical.strip
#print Cubical.along
#check Cubical.along_apply
#print Cubical.along_apply
#print axioms Cubical.along_apply
#check Cubical.along_step
#print Cubical.along_step
#print axioms Cubical.along_step
#check Cubical.along_diff
#print Cubical.along_diff
#print axioms Cubical.along_diff
#check Cubical.interval_exact
#print Cubical.interval_exact
#print axioms Cubical.interval_exact

/- TimeFilling -/
#print Cubical.PositiveExact
#check Cubical.strip_filling
#print Cubical.strip_filling
#print axioms Cubical.strip_filling
#check Cubical.circle_filling
#print Cubical.circle_filling
#print axioms Cubical.circle_filling
#check Cubical.box_positive
#print Cubical.box_positive
#print axioms Cubical.box_positive
#check Cubical.box_strip
#print Cubical.box_strip
#print axioms Cubical.box_strip
#check Cubical.box_circle
#print Cubical.box_circle
#print axioms Cubical.box_circle

/- DualBox -/
#print Cubical.dualGrid
#print Cubical.gridCell
#check Cubical.grid_entry
#print Cubical.grid_entry
#print axioms Cubical.grid_entry
#print Cubical.dualRegion
#print Cubical.unsign
#print Cubical.resign
#check Cubical.unsign_resign
#print Cubical.unsign_resign
#print axioms Cubical.unsign_resign
#check Cubical.unsign_d
#print Cubical.unsign_d
#print axioms Cubical.unsign_d
#check Cubical.dual_positive
#print Cubical.dual_positive
#print axioms Cubical.dual_positive
#check Cubical.dual_box_filling
#print Cubical.dual_box_filling
#print axioms Cubical.dual_box_filling

/- Obstruction -/
#print Cubical.timeCut
#check Cubical.timeCut_closed
#print Cubical.timeCut_closed
#print axioms Cubical.timeCut_closed
#check Cubical.timeCut_pair
#print Cubical.timeCut_pair
#print axioms Cubical.timeCut_pair
#print Cubical.timeGradient
#print Cubical.previousBoundary
#check Cubical.gradient_pair
#print Cubical.gradient_pair
#print axioms Cubical.gradient_pair
#check Cubical.circle_decomposition
#print Cubical.circle_decomposition
#print axioms Cubical.circle_decomposition
#check Cubical.circle_one_iff
#print Cubical.circle_one_iff
#print axioms Cubical.circle_one_iff

/- TimeLoop -/
#print Cubical.timeLoop
#check Cubical.timeLoop_pair
#print Cubical.timeLoop_pair
#print axioms Cubical.timeLoop_pair
#check Cubical.timeLoop_cycle
#print Cubical.timeLoop_cycle
#print axioms Cubical.timeLoop_cycle
#check Cubical.timeLoop_inside
#print Cubical.timeLoop_inside
#print axioms Cubical.timeLoop_inside
#check Cubical.timeLoop_not_boundary
#print Cubical.timeLoop_not_boundary
#print axioms Cubical.timeLoop_not_boundary

#check Cubical.extend_closed_at
#print Cubical.extend_closed_at
#print axioms Cubical.extend_closed_at

private def wrapped : Segment 5 := ⟨4,3,by decide⟩
private def one : Segment 1 := ⟨0,0,by decide⟩
private def edgeValue (i : ZMod 5) : ZMod 4 := if i = 4 then 1 else if i = 0 then 3 else 2
private def B : Box 2 5 := fun _ => wrapped

example : wrapped.edge 4 ∧ wrapped.edge 0 ∧ wrapped.edge 1 ∧ wrapped.vertex 2 ∧
    ¬ wrapped.edge 2 ∧ ¬ wrapped.vertex 3 := by
  unfold Segment.edge Segment.vertex
  decide

example : one.vertex 0 ∧ ¬ one.edge 0 := by
  unfold Segment.edge Segment.vertex
  decide

example : pathSum 4 edgeValue 4 = 0 ∧ pathSum 4 edgeValue 0 = 1 ∧
    pathSum 4 edgeValue 1 = 0 ∧ pathSum 4 edgeValue 2 = 2 := by decide

#check box_strip (N := 4) (p := -1) B one (by decide)
#check box_circle (N := 4) (p := 0) (M := 1) B (by decide)
#check strip_filling (p := -1) (dual_positive (ZMod 4) B) one (by decide)
#check circle_filling (p := 0) (M := 7) (dual_positive (ZMod 4) B) (by decide)
#check circle_one_iff (N := 4) (M := 1) B

private abbrev X := torus (ZMod 4) 2 5
private def a : Cell 2 5 0 := ⟨(fun _ => 4, ∅),by simp⟩
private theorem ha : InBox B 0 a := by
  intro i
  simp [a, B, wrapped, Segment.vertex]

example : Supported (whole X (InBox B) 0 1) (timeLoop X 0 1 a) :=
  timeLoop_inside B a ha

example : previousBoundary (Spacetime.product X 1) (-1) 0 (by decide)
    (timeLoop X 0 1 a) = 0 :=
  timeLoop_cycle X (-1) 0 (by decide) (degree_zero_diff (ZMod 4)) a

example (y : Spacetime.Col X 1 1) :
    (Spacetime.product X 1).boundary 0 y ≠ timeLoop X 0 1 a := by
  letI : Nontrivial (ZMod 4) := ⟨⟨0,1,by decide⟩⟩
  exact timeLoop_not_boundary a y
