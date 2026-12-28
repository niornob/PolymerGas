import PolymerGas

open PolymerGas PolymerGas.Cubical
open scoped Classical

/- Cells -/
#print Cubical.Vertex
#print Cubical.Cube
#print Cubical.Cell
#print Cubical.face
#check Cubical.face_comm
#print Cubical.face_comm
#print axioms Cubical.face_comm
#check Cubical.face_degree
#print Cubical.face_degree
#print axioms Cubical.face_degree
#check Cubical.degree_bounds
#print Cubical.degree_bounds
#print axioms Cubical.degree_bounds
#check Cubical.face_period_one
#print Cubical.face_period_one
#print axioms Cubical.face_period_one
#print Cubical.splitCell
#check Cubical.card_cell
#print Cubical.card_cell
#print axioms Cubical.card_cell

/- Signs -/
#print Cubical.coeff
#check Cubical.coeff_swap
#print Cubical.coeff_swap
#print axioms Cubical.coeff_swap

/- Cancel -/
#check Cubical.sum_skew
#print Cubical.sum_skew
#print axioms Cubical.sum_skew

/- Boundary -/
#print Cubical.diff
#check Cubical.diff_sq
#print Cubical.diff_sq
#print axioms Cubical.diff_sq
#print Cubical.entry
#check Cubical.period_one
#print Cubical.period_one
#print axioms Cubical.period_one
#check Cubical.sum_faces
#print Cubical.sum_faces
#print axioms Cubical.sum_faces
#print Cubical.matrix
#check Cubical.square
#print Cubical.square
#print axioms Cubical.square
#print Cubical.torus
#check Cubical.torus_d
#print Cubical.torus_d
#print axioms Cubical.torus_d

/- Complement -/
#check Cubical.prefix_compl
#print Cubical.prefix_compl
#print axioms Cubical.prefix_compl
#check Cubical.compl_erase
#print Cubical.compl_erase
#print axioms Cubical.compl_erase

/- Pairing -/
#print Cubical.partner
#print Cubical.inversePartner
#check Cubical.inverse_partner
#print Cubical.inverse_partner
#print axioms Cubical.inverse_partner
#check Cubical.partner_inverse
#print Cubical.partner_inverse
#print axioms Cubical.partner_inverse
#check Cubical.compl_degree
#print Cubical.compl_degree
#print axioms Cubical.compl_degree
#print Cubical.pairing
#check Cubical.partner_face
#print Cubical.partner_face
#print axioms Cubical.partner_face
#check Cubical.face_duality
#print Cubical.face_duality
#print axioms Cubical.face_duality

/- Dual -/
#print Cubical.orientation
#check Cubical.orientation_square
#print Cubical.orientation_square
#print axioms Cubical.orientation_square
#check Cubical.orientation_erase
#print Cubical.orientation_erase
#print axioms Cubical.orientation_erase
#check Cubical.dual_sign
#print Cubical.dual_sign
#print axioms Cubical.dual_sign
#print Cubical.dualEntry
#check Cubical.dual_incidence
#print Cubical.dual_incidence
#print axioms Cubical.dual_incidence
#print Cubical.dual

/- Axes -/
#print Cubical.axes
#check Cubical.axes_old
#print Cubical.axes_old
#print axioms Cubical.axes_old
#check Cubical.axes_last
#print Cubical.axes_last
#print axioms Cubical.axes_last
#check Cubical.axes_card
#print Cubical.axes_card
#print axioms Cubical.axes_card
#check Cubical.axes_erase
#print Cubical.axes_erase
#print axioms Cubical.axes_erase
#check Cubical.axes_end
#print Cubical.axes_end
#print axioms Cubical.axes_end
#check Cubical.coeff_old
#print Cubical.coeff_old
#print axioms Cubical.coeff_old
#check Cubical.coeff_last
#print Cubical.coeff_last
#print axioms Cubical.coeff_last

/- Prism -/
#print Cubical.prism
#print Cubical.project
#check Cubical.project_prism
#print Cubical.project_prism
#print axioms Cubical.project_prism
#check Cubical.prism_project
#print Cubical.prism_project
#print axioms Cubical.prism_project
#check Cubical.prism_eq
#print Cubical.prism_eq
#print axioms Cubical.prism_eq
#check Cubical.face_old
#print Cubical.face_old
#print axioms Cubical.face_old
#check Cubical.face_end
#print Cubical.face_end
#print axioms Cubical.face_end
#check Cubical.diff_horizontal
#print Cubical.diff_horizontal
#print axioms Cubical.diff_horizontal
#check Cubical.diff_vertical
#print Cubical.diff_vertical
#print axioms Cubical.diff_vertical

/- Product -/
#print Cubical.stack
#check Cubical.stack_bijective
#print Cubical.stack_bijective
#print axioms Cubical.stack_bijective
#print Cubical.stackEquiv
#check Cubical.product_diff
#print Cubical.product_diff
#print axioms Cubical.product_diff
#check Cubical.product_entry
#print Cubical.product_entry
#print axioms Cubical.product_entry

/- Closure -/
#print Cubical.IsFace
#check Cubical.IsFace.refl
#print Cubical.IsFace.refl
#print axioms Cubical.IsFace.refl
#check Cubical.IsFace.trans
#print Cubical.IsFace.trans
#print axioms Cubical.IsFace.trans
#check Cubical.endpoint_face
#print Cubical.endpoint_face
#print axioms Cubical.endpoint_face
#check Cubical.entry_face
#print Cubical.entry_face
#print axioms Cubical.entry_face
#print Cubical.contact
#check Cubical.meet_iff_vertex
#print Cubical.meet_iff_vertex
#print axioms Cubical.meet_iff_vertex
#check Cubical.localRows
#print Cubical.localRows
#print axioms Cubical.localRows
#check Cubical.dual_localRows
#print Cubical.dual_localRows
#print axioms Cubical.dual_localRows

/- Degree -/
#print Cubical.offset
#check Cubical.corner
#print Cubical.corner
#print axioms Cubical.corner
#check Cubical.degree_bound
#print Cubical.degree_bound
#print axioms Cubical.degree_bound

/- Small periodic grids. Axes remain distinct even when vertices coincide. -/
example : Fintype.card (Cell 0 1 0) = 1 := card_cell 0 1 0
example : Fintype.card (Cell 3 2 2) = 24 := card_cell 3 2 2
example (c : Cell 3 2 (-1)) : False := by have := degree_bounds c; omega
example (c : Cell 2 2 3) : False := by have := degree_bounds c; omega

private def edgeX {L : ℕ} (x y : ZMod L) : Cube 2 L := (![x,y], {0})
private def edgeY {L : ℕ} (x y : ZMod L) : Cube 2 L := (![x,y], {1})
private def tile {L : ℕ} (x y : ZMod L) : Cube 2 L := (![x,y], {0,1})

example : entry (ZMod 4) (edgeX 0 0) (tile (0 : ZMod 1) 0) = 0 :=
  period_one _ _ _
example : IsFace (edgeX 0 0) (tile (0 : ZMod 1) 0) := by
  have h := endpoint_face (tile (0 : ZMod 1) 0) 1 (by decide) 0 (.inl rfl)
  have he : face (tile (0 : ZMod 1) 0) 1 0 = edgeX 0 0 := by decide
  exact he ▸ h

/- The square crossing both periodic seams has boundary
H(1,1) + V(0,1) - H(1,0) - V(1,1). -/
example :
    entry (ZMod 4) (edgeX 1 1) (tile (1 : ZMod 2) 1) = 1 ∧
    entry (ZMod 4) (edgeY 0 1) (tile (1 : ZMod 2) 1) = 1 ∧
    entry (ZMod 4) (edgeX 1 0) (tile (1 : ZMod 2) 1) = 3 ∧
    entry (ZMod 4) (edgeY 1 1) (tile (1 : ZMod 2) 1) = 3 := by decide

/- Dual edges point up and left after the half-unit translation. -/
example :
    partner (edgeX (0 : ZMod 3) 0) = edgeY 0 2 ∧
    partner (edgeY (0 : ZMod 3) 0) = edgeX 2 0 ∧
    orientation (ZMod 4) ({1} : Finset (Fin 2)) = 1 ∧
    orientation (ZMod 4) ({0} : Finset (Fin 2)) = 3 := by decide

example (a : (torus (ZMod 4) 2 2).cell 0) (c : (torus (ZMod 4) 2 2).cell (0+1+1)) :
    ((torus (ZMod 4) 2 2).bd 0 * (torus (ZMod 4) 2 2).bd (0+1)) a c = 0 := by
  rw [Cellular.square, Matrix.zero_apply]

example : (contact 2 2 1).DegreeLE 7 := degree_bound 2 2 1
example : (contact 2 1 1).LocalRows ((torus (ZMod 4) 2 1).bd 0) :=
  localRows (ZMod 4) 2 1 0
example : (contact 3 2 1).LocalRows ((dual (ZMod 4) 3 2).bd 2) :=
  dual_localRows (ZMod 4) 3 2 2

#check Duality.fixed_charge (dual (ZMod 4) 3 2) 1
#check (Duality.ofDual (dual (ZMod 4) 2 2) 0 0).trotter 1
#check (Duality.ofDual (dual (ZMod 4) 3 2) 0 1).trotter 3
#check Gas.Contact.rooted_support_count (contact 3 2 1)
