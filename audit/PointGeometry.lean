import PolymerGas

open PolymerGas PolymerGas.Point
open scoped Classical
noncomputable section

#check PolymerGas.Point.Fillings
#check PolymerGas.Point.InReach
#check PolymerGas.Point.Located
#check PolymerGas.Point.MovingRoots
#check PolymerGas.Point.NeighborCode
#check PolymerGas.Point.Pure
#check PolymerGas.Point.RootEstimate
#check PolymerGas.Point.SharedBox
#check PolymerGas.Point.SmallExpansion
#check PolymerGas.Point.SmallLabel
#check PolymerGas.Point.TestBound
#check PolymerGas.Point.Token
#check PolymerGas.Point.WithinBoxes
#check PolymerGas.Point.coord
#check PolymerGas.Point.crossTerm
#check PolymerGas.Point.current
#check PolymerGas.Point.doubleWeight
#check PolymerGas.Point.extent
#check PolymerGas.Point.influence
#check PolymerGas.Point.interaction
#check PolymerGas.Point.internal
#check PolymerGas.Point.latticeDegree
#check PolymerGas.Point.locationFactor
#check PolymerGas.Point.magnetic
#check PolymerGas.Point.mate
#check PolymerGas.Point.nearSites
#check PolymerGas.Point.neighborCode
#check PolymerGas.Point.neighborType
#check PolymerGas.Point.offset
#check PolymerGas.Point.pairFactor
#check PolymerGas.Point.pointKernel
#check PolymerGas.Point.pullCol
#check PolymerGas.Point.reduceCell
#check PolymerGas.Point.reduceCube
#check PolymerGas.Point.reduceSite
#check PolymerGas.Point.reduceToken
#check PolymerGas.Point.reverseCol
#check PolymerGas.Point.rootCapacity
#check PolymerGas.Point.shapeSite
#check PolymerGas.Point.siteCube
#check PolymerGas.Point.siteKind
#check PolymerGas.Point.sliceMass
#check PolymerGas.Point.smallCost
#check PolymerGas.Point.smallWeight
#check PolymerGas.Point.spatialDegree
#check PolymerGas.Point.testSites
#check PolymerGas.Point.tokenCube

#check PolymerGas.Point.bounded_maximum
#print PolymerGas.Point.bounded_maximum
#print axioms PolymerGas.Point.bounded_maximum

#check PolymerGas.Point.contact_location
#print PolymerGas.Point.contact_location
#print axioms PolymerGas.Point.contact_location

#check PolymerGas.Point.core_test
#print PolymerGas.Point.core_test
#print axioms PolymerGas.Point.core_test

#check PolymerGas.Point.cover_mass
#print PolymerGas.Point.cover_mass
#print axioms PolymerGas.Point.cover_mass

#check PolymerGas.Point.cross_location
#print PolymerGas.Point.cross_location
#print axioms PolymerGas.Point.cross_location

#check PolymerGas.Point.cross_split
#print PolymerGas.Point.cross_split
#print axioms PolymerGas.Point.cross_split

#check PolymerGas.Point.cross_symm
#print PolymerGas.Point.cross_symm
#print axioms PolymerGas.Point.cross_symm

#check PolymerGas.Point.current_active
#print PolymerGas.Point.current_active
#print axioms PolymerGas.Point.current_active

#check PolymerGas.Point.current_size
#print PolymerGas.Point.current_size
#print axioms PolymerGas.Point.current_size

#check PolymerGas.Point.degree_at_lift
#print PolymerGas.Point.degree_at_lift
#print axioms PolymerGas.Point.degree_at_lift

#check PolymerGas.Point.degree_attained
#print PolymerGas.Point.degree_attained
#print axioms PolymerGas.Point.degree_attained

#check PolymerGas.Point.degree_le
#print PolymerGas.Point.degree_le
#print axioms PolymerGas.Point.degree_le

#check PolymerGas.Point.degree_maximum
#print PolymerGas.Point.degree_maximum
#print axioms PolymerGas.Point.degree_maximum

#check PolymerGas.Point.dual_lower
#print PolymerGas.Point.dual_lower
#print axioms PolymerGas.Point.dual_lower

#check PolymerGas.Point.dual_upper
#print PolymerGas.Point.dual_upper
#print axioms PolymerGas.Point.dual_upper

#check PolymerGas.Point.eventually_small_expansion
#print PolymerGas.Point.eventually_small_expansion
#print axioms PolymerGas.Point.eventually_small_expansion

#check PolymerGas.Point.face_coord
#print PolymerGas.Point.face_coord
#print axioms PolymerGas.Point.face_coord

#check PolymerGas.Point.family_test
#print PolymerGas.Point.family_test
#print axioms PolymerGas.Point.family_test

#check PolymerGas.Point.fill_pieces
#print PolymerGas.Point.fill_pieces
#print axioms PolymerGas.Point.fill_pieces

#check PolymerGas.Point.finite_neighbors
#print PolymerGas.Point.finite_neighbors
#print axioms PolymerGas.Point.finite_neighbors

#check PolymerGas.Point.in_reach_mono
#print PolymerGas.Point.in_reach_mono
#print axioms PolymerGas.Point.in_reach_mono

#check PolymerGas.Point.interaction_diff
#print PolymerGas.Point.interaction_diff
#print axioms PolymerGas.Point.interaction_diff

#check PolymerGas.Point.interaction_location
#print PolymerGas.Point.interaction_location
#print axioms PolymerGas.Point.interaction_location

#check PolymerGas.Point.interaction_norm
#print PolymerGas.Point.interaction_norm
#print axioms PolymerGas.Point.interaction_norm

#check PolymerGas.Point.interaction_sum
#print PolymerGas.Point.interaction_sum
#print axioms PolymerGas.Point.interaction_sum

#check PolymerGas.Point.internal_phase
#print PolymerGas.Point.internal_phase
#print axioms PolymerGas.Point.internal_phase

#check PolymerGas.Point.kernel_diagonal
#print PolymerGas.Point.kernel_diagonal
#print axioms PolymerGas.Point.kernel_diagonal

#check PolymerGas.Point.kernel_norm
#print PolymerGas.Point.kernel_norm
#print axioms PolymerGas.Point.kernel_norm

#check PolymerGas.Point.kernel_symmetric
#print PolymerGas.Point.kernel_symmetric
#print axioms PolymerGas.Point.kernel_symmetric

#check PolymerGas.Point.label_filled
#print PolymerGas.Point.label_filled
#print axioms PolymerGas.Point.label_filled

#check PolymerGas.Point.lattice_bound
#print PolymerGas.Point.lattice_bound
#print axioms PolymerGas.Point.lattice_bound

#check PolymerGas.Point.lattice_cold_region
#print PolymerGas.Point.lattice_cold_region
#print axioms PolymerGas.Point.lattice_cold_region

#check PolymerGas.Point.lattice_point_large_bound
#print PolymerGas.Point.lattice_point_large_bound
#print axioms PolymerGas.Point.lattice_point_large_bound

#check PolymerGas.Point.lattice_point_roots
#print PolymerGas.Point.lattice_point_roots
#print axioms PolymerGas.Point.lattice_point_roots

#check PolymerGas.Point.lattice_root_count
#print PolymerGas.Point.lattice_root_count
#print axioms PolymerGas.Point.lattice_root_count

#check PolymerGas.Point.layer_maximum
#print PolymerGas.Point.layer_maximum
#print axioms PolymerGas.Point.layer_maximum

#check PolymerGas.Point.lift_card
#print PolymerGas.Point.lift_card
#print axioms PolymerGas.Point.lift_card

#check PolymerGas.Point.lift_covered
#print PolymerGas.Point.lift_covered
#print axioms PolymerGas.Point.lift_covered

#check PolymerGas.Point.lift_lower
#print PolymerGas.Point.lift_lower
#print axioms PolymerGas.Point.lift_lower

#check PolymerGas.Point.lift_neighbor
#print PolymerGas.Point.lift_neighbor
#print axioms PolymerGas.Point.lift_neighbor

#check PolymerGas.Point.lift_token
#print PolymerGas.Point.lift_token
#print axioms PolymerGas.Point.lift_token

#check PolymerGas.Point.lift_upper
#print PolymerGas.Point.lift_upper
#print axioms PolymerGas.Point.lift_upper

#check PolymerGas.Point.locate_root
#print PolymerGas.Point.locate_root
#print axioms PolymerGas.Point.locate_root

#check PolymerGas.Point.located_mass
#print PolymerGas.Point.located_mass
#print axioms PolymerGas.Point.located_mass

#check PolymerGas.Point.lower_cell
#print PolymerGas.Point.lower_cell
#print axioms PolymerGas.Point.lower_cell

#check PolymerGas.Point.magnetic_active
#print PolymerGas.Point.magnetic_active
#print axioms PolymerGas.Point.magnetic_active

#check PolymerGas.Point.magnetic_size
#print PolymerGas.Point.magnetic_size
#print axioms PolymerGas.Point.magnetic_size

#check PolymerGas.Point.mate_coord
#print PolymerGas.Point.mate_coord
#print axioms PolymerGas.Point.mate_coord

#check PolymerGas.Point.mate_entry
#print PolymerGas.Point.mate_entry
#print axioms PolymerGas.Point.mate_entry

#check PolymerGas.Point.meet_in_reach
#print PolymerGas.Point.meet_in_reach
#print axioms PolymerGas.Point.meet_in_reach

#check PolymerGas.Point.moving_roots
#print PolymerGas.Point.moving_roots
#print axioms PolymerGas.Point.moving_roots

#check PolymerGas.Point.near_capacity
#print PolymerGas.Point.near_capacity
#print axioms PolymerGas.Point.near_capacity

#check PolymerGas.Point.near_sites_card
#print PolymerGas.Point.near_sites_card
#print axioms PolymerGas.Point.near_sites_card

#check PolymerGas.Point.near_union_card
#print PolymerGas.Point.near_union_card
#print axioms PolymerGas.Point.near_union_card

#check PolymerGas.Point.nearby_mass
#print PolymerGas.Point.nearby_mass
#print axioms PolymerGas.Point.nearby_mass

#check PolymerGas.Point.neighbor_coord
#print PolymerGas.Point.neighbor_coord
#print axioms PolymerGas.Point.neighbor_coord

#check PolymerGas.Point.neighbor_injective
#print PolymerGas.Point.neighbor_injective
#print axioms PolymerGas.Point.neighbor_injective

#check PolymerGas.Point.offset_injective
#print PolymerGas.Point.offset_injective
#print axioms PolymerGas.Point.offset_injective

#check PolymerGas.Point.pair_filled
#print PolymerGas.Point.pair_filled
#print axioms PolymerGas.Point.pair_filled

#check PolymerGas.Point.pair_norm
#print PolymerGas.Point.pair_norm
#print axioms PolymerGas.Point.pair_norm

#check PolymerGas.Point.part_subset
#print PolymerGas.Point.part_subset
#print axioms PolymerGas.Point.part_subset

#check PolymerGas.Point.partner_coord
#print PolymerGas.Point.partner_coord
#print axioms PolymerGas.Point.partner_coord

#check PolymerGas.Point.partner_span
#print PolymerGas.Point.partner_span
#print axioms PolymerGas.Point.partner_span

#check PolymerGas.Point.point_interactions
#print PolymerGas.Point.point_interactions
#print axioms PolymerGas.Point.point_interactions

#check PolymerGas.Point.point_kp
#print PolymerGas.Point.point_kp
#print axioms PolymerGas.Point.point_kp

#check PolymerGas.Point.primitive_boxes
#print PolymerGas.Point.primitive_boxes
#print axioms PolymerGas.Point.primitive_boxes

#check PolymerGas.Point.primitive_hit
#print PolymerGas.Point.primitive_hit
#print axioms PolymerGas.Point.primitive_hit

#check PolymerGas.Point.pull_boundary
#print PolymerGas.Point.pull_boundary
#print axioms PolymerGas.Point.pull_boundary

#check PolymerGas.Point.pure_site
#print PolymerGas.Point.pure_site
#print axioms PolymerGas.Point.pure_site

#check PolymerGas.Point.reduce_cell_onto
#print PolymerGas.Point.reduce_cell_onto
#print axioms PolymerGas.Point.reduce_cell_onto

#check PolymerGas.Point.reduce_inverse
#print PolymerGas.Point.reduce_inverse
#print axioms PolymerGas.Point.reduce_inverse

#check PolymerGas.Point.reduce_partner
#print PolymerGas.Point.reduce_partner
#print axioms PolymerGas.Point.reduce_partner

#check PolymerGas.Point.reduce_site_onto
#print PolymerGas.Point.reduce_site_onto
#print axioms PolymerGas.Point.reduce_site_onto

#check PolymerGas.Point.reverse_at
#print PolymerGas.Point.reverse_at
#print axioms PolymerGas.Point.reverse_at

#check PolymerGas.Point.reverse_boundary
#print PolymerGas.Point.reverse_boundary
#print axioms PolymerGas.Point.reverse_boundary

#check PolymerGas.Point.reverse_closed
#print PolymerGas.Point.reverse_closed
#print axioms PolymerGas.Point.reverse_closed

#check PolymerGas.Point.reverse_size
#print PolymerGas.Point.reverse_size
#print axioms PolymerGas.Point.reverse_size

#check PolymerGas.Point.shape_ext
#print PolymerGas.Point.shape_ext
#print axioms PolymerGas.Point.shape_ext

#check PolymerGas.Point.shared_span
#print PolymerGas.Point.shared_span
#print axioms PolymerGas.Point.shared_span

#check PolymerGas.Point.site_determined
#print PolymerGas.Point.site_determined
#print axioms PolymerGas.Point.site_determined

#check PolymerGas.Point.site_projection
#print PolymerGas.Point.site_projection
#print axioms PolymerGas.Point.site_projection

#check PolymerGas.Point.small_expansion
#print PolymerGas.Point.small_expansion
#print axioms PolymerGas.Point.small_expansion

#check PolymerGas.Point.small_fillings
#print PolymerGas.Point.small_fillings
#print axioms PolymerGas.Point.small_fillings

#check PolymerGas.Point.small_kp
#print PolymerGas.Point.small_kp
#print axioms PolymerGas.Point.small_kp

#check PolymerGas.Point.small_weight_norm
#print PolymerGas.Point.small_weight_norm
#print axioms PolymerGas.Point.small_weight_norm

#check PolymerGas.Point.span_digit
#print PolymerGas.Point.span_digit
#print axioms PolymerGas.Point.span_digit

#check PolymerGas.Point.spatial_degree_pos
#print PolymerGas.Point.spatial_degree_pos
#print axioms PolymerGas.Point.spatial_degree_pos

#check PolymerGas.Point.surface_boxes
#print PolymerGas.Point.surface_boxes
#print axioms PolymerGas.Point.surface_boxes

#check PolymerGas.Point.surface_hit
#print PolymerGas.Point.surface_hit
#print axioms PolymerGas.Point.surface_hit

#check PolymerGas.Point.switch_filling
#print PolymerGas.Point.switch_filling
#print axioms PolymerGas.Point.switch_filling

#check PolymerGas.Point.token_coord
#print PolymerGas.Point.token_coord
#print axioms PolymerGas.Point.token_coord

#check PolymerGas.Point.torus_degree
#print PolymerGas.Point.torus_degree
#print axioms PolymerGas.Point.torus_degree

#check PolymerGas.Point.upper_cell
#print PolymerGas.Point.upper_cell
#print axioms PolymerGas.Point.upper_cell

#check PolymerGas.Point.varying_active_roots
#print PolymerGas.Point.varying_active_roots
#print axioms PolymerGas.Point.varying_active_roots

#check PolymerGas.Point.varying_face_roots
#print PolymerGas.Point.varying_face_roots
#print axioms PolymerGas.Point.varying_face_roots

#check PolymerGas.Point.weight_locations
#print PolymerGas.Point.weight_locations
#print axioms PolymerGas.Point.weight_locations

open Cubical Gas Filter

-- Base cases for the three auxiliary counting arguments.
example : ∃ m : ℕ, m = 0 ∧ ∀ n : ℕ, n = 0 → n ≤ m :=
  bounded_maximum (· = 0) rfl 0 (fun _ he => he.le)

example : ∃ t : Finset ℤ, t.card = (∅ : Finset Bool).card ∧ ∀ i ∈ t, i < 0 :=
  lift_card (fun _ => false) _ ∅ (by simp)

example : Point.offset 0 (-2) = 0 ∧ Point.offset 0 2 = 4 := by decide

-- A dual face sees the shifted third coordinate.
example (x : Vertex 3 0) :
    (partner (x,{0,1})).1 0 = x 0 ∧ (partner (x,{0,1})).1 2 = x 2 - 1 := by
  simp [partner]

example (x : Vertex 3 0) (w : Cube 3 0) (h : IsFace w (partner (x,{0,1}))) :
    coord (x,{0,1}) 2 - 1 ≤ coord w 2 ∧ coord w 2 ≤ coord (x,{0,1}) 2 :=
  partner_coord h 2

-- Even when endpoints coincide, the three types of sites stay distinct.
example : Fintype.card (TorusSite 3 1) = 7 := by rw [site_card]; rfl
example : (spatialGraph 3 1).DegreeLE (spatialDegree 3) := torus_degree 3 1
example : 0 < spatialDegree 3 := spatial_degree_pos (by decide)
example (i : TorusSite 3 0) :
    Fintype.card ((spatialGraph 3 2).Neighbor (reduceSite 2 i)) ≤ latticeDegree i :=
  degree_at_lift 2 i

example (i : TorusSite 3 1) : i ∈ nearSites 0 i :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,meet_in_reach ((spatialGraph 3 1).self i) 0⟩

example (i : TorusSite 3 16) : (nearSites 1 i).card ≤ 7 * 34^3 :=
  near_sites_card 1 i

-- A composite coefficient ring and the lowest dimension where the dual cycle has positive degree.
example (σ : Tile 3 16 → ZMod 4) :
    (sites (reverseCol (D := 3) (L := 16) (p := 0+1+1) (q := 1) (by decide) σ)).card =
      (sites σ).card := reverse_size _ _

example (x : TorusField 4 3 16) (hx : Legal (torus (ZMod 4) 3 16) x)
    (hs : extent x = 1) : Nonempty (Fillings x) := by
  apply small_fillings le_rfl le_rfl hx
  change ¬ (16 ≤ 8 * extent x)
  rw [hs]
  decide

example (x : TorusField 4 3 16) (hs : extent x = 2) : Large x := by
  change 16 ≤ 8 * extent x
  rw [hs]

example (a x : TorusField 4 3 16) (ha : Pure x) :
    testSites a x = coreSites (profileOf a) := if_pos ha

example (x : TorusField 4 3 16) (F : Fillings x) (hν : current x = 0) :
    F.surface = 0 := by
  funext c
  by_contra hn
  obtain ⟨b,hb,_⟩ := F.atFace c hn
  exact hb (congrFun hν b)

example (x : TorusField 4 3 16) (F : Fillings x) (hσ : magnetic x = 0) :
    F.primitive = 0 := by
  funext b
  by_contra hn
  obtain ⟨c,hc,_⟩ := F.atEdge b hn
  exact hc (congrFun hσ c)

example (x : SmallLabel 4 3 16) : pointKernel x x = -1 := kernel_diagonal x
example (a x : SmallLabel 4 3 16) : pointKernel a x = pointKernel x a :=
  kernel_symmetric le_rfl le_rfl a x

example (z : SmallLabel 4 3 16 → ℂ) (γ : ℝ) (h : SmallExpansion z γ) :
    Cluster.partition pointKernel z ≠ 0 := h.2.2.2.1

-- An empty interaction family imposes no extra cost.
example (S : Finset (TorusField 4 3 16)) (w : TorusField 4 3 16 → ℝ) :
    (∑ x ∈ S, ‖1 - ∏ a ∈ (∅ : Finset (TorusField 4 3 16)), pairFactor a x‖ * w x) = 0 := by
  simp

-- The lattice bound needs no degree hypothesis on the torus.
example (S : Finset (Profile 4 3 1)) (r : TorusSite 3 1)
    (h : ∀ x ∈ S, RootProfile r 1 0 0 x) : S.card ≤ 8 := by
  simpa [rootCount] using lattice_root_count S h

end
