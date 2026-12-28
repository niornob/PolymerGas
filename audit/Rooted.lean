import PolymerGas

open PolymerGas PolymerGas.Point
open scoped Classical
noncomputable section

#check PolymerGas.Point.AtRoot
#check PolymerGas.Point.prefactor
#check PolymerGas.Point.activeSum
#check PolymerGas.Point.CommonSite
#check PolymerGas.Point.Agreement
#check PolymerGas.Point.records
#check PolymerGas.Point.scalarLabel
#check PolymerGas.Point.scalarPolymer
#check PolymerGas.Point.treeRate
#check PolymerGas.Point.pureRate
#check PolymerGas.Point.coreSites
#check PolymerGas.Point.linkSurvey
#check PolymerGas.Point.tileSurvey
#check PolymerGas.Point.sitesPerCell
#check PolymerGas.Point.interactionCost
#check PolymerGas.Point.vertexQ
#check PolymerGas.Point.faceX
#check PolymerGas.Point.edgeU
#check PolymerGas.Point.staticLimit
#check PolymerGas.Point.sourceLimit
#check PolymerGas.Point.faceSum
#check PolymerGas.Point.edgeSum
#check PolymerGas.Point.Hybrid
#check PolymerGas.Point.gamma
#check PolymerGas.Point.tilt
#check PolymerGas.Point.eta
#check PolymerGas.Point.vertexRate
#check PolymerGas.Point.edgeRate
#check PolymerGas.Point.faceRate
#check PolymerGas.Point.rootCost
#check PolymerGas.Point.rootFactor
#check PolymerGas.Point.Vtx
#check PolymerGas.Point.Link
#check PolymerGas.Point.Tile
#check PolymerGas.Point.Profile
#check PolymerGas.Point.live
#check PolymerGas.Point.footprint
#check PolymerGas.Point.rootValue
#check PolymerGas.Point.RootProfile
#check PolymerGas.Point.axis
#check PolymerGas.Point.tip
#check PolymerGas.Point.linkAnswer
#check PolymerGas.Point.tileAnswer
#check PolymerGas.Point.queries
#check PolymerGas.Point.TorusField
#check PolymerGas.Point.profileOf
#check PolymerGas.Point.RootedField
#check PolymerGas.Point.rootCount
#check PolymerGas.Point.RootSums
#check PolymerGas.Point.Large
#check PolymerGas.Point.rootChoice
#check PolymerGas.Point.volumeTail
#check PolymerGas.Point.Survey
#check PolymerGas.Point.successes
#check PolymerGas.Point.Within
#check PolymerGas.Point.Varies
#check PolymerGas.Point.Separates
#check PolymerGas.Point.removeQuery
#check PolymerGas.Point.coldLimit
#check PolymerGas.Point.origin
#check PolymerGas.Point.uniformSum
#check PolymerGas.Point.fieldCost
#check PolymerGas.Point.vertexCount
#check PolymerGas.Point.linkCount
#check PolymerGas.Point.tileCount
#check PolymerGas.Point.rootWeight
#check PolymerGas.Point.edgePenalty

#check PolymerGas.Point.active_roots
#print PolymerGas.Point.active_roots
#print axioms PolymerGas.Point.active_roots

#check PolymerGas.Point.vertices_meet
#print PolymerGas.Point.vertices_meet
#print axioms PolymerGas.Point.vertices_meet

#check PolymerGas.Point.vertex_edge
#print PolymerGas.Point.vertex_edge
#print axioms PolymerGas.Point.vertex_edge

#check PolymerGas.Point.vertex_face
#print PolymerGas.Point.vertex_face
#print axioms PolymerGas.Point.vertex_face

#check PolymerGas.Point.common_link
#print PolymerGas.Point.common_link
#print axioms PolymerGas.Point.common_link

#check PolymerGas.Point.common_tile
#print PolymerGas.Point.common_tile
#print axioms PolymerGas.Point.common_tile

#check PolymerGas.Point.common_vertex
#print PolymerGas.Point.common_vertex
#print axioms PolymerGas.Point.common_vertex

#check PolymerGas.Point.answer_count
#print PolymerGas.Point.answer_count
#print axioms PolymerGas.Point.answer_count

#check PolymerGas.Point.uniform_decay
#print PolymerGas.Point.uniform_decay
#print axioms PolymerGas.Point.uniform_decay

#check PolymerGas.Point.scalar_cost
#print PolymerGas.Point.scalar_cost
#print axioms PolymerGas.Point.scalar_cost

#check PolymerGas.Point.eventually_cost
#print PolymerGas.Point.eventually_cost
#print axioms PolymerGas.Point.eventually_cost

#check PolymerGas.Point.link_successes
#print PolymerGas.Point.link_successes
#print axioms PolymerGas.Point.link_successes

#check PolymerGas.Point.tile_successes
#print PolymerGas.Point.tile_successes
#print axioms PolymerGas.Point.tile_successes

#check PolymerGas.Point.filter_pool
#print PolymerGas.Point.filter_pool
#print axioms PolymerGas.Point.filter_pool

#check PolymerGas.Point.links_within
#print PolymerGas.Point.links_within
#print axioms PolymerGas.Point.links_within

#check PolymerGas.Point.tiles_within
#print PolymerGas.Point.tiles_within
#print axioms PolymerGas.Point.tiles_within

#check PolymerGas.Point.records_step
#print PolymerGas.Point.records_step
#print axioms PolymerGas.Point.records_step

#check PolymerGas.Point.decision_step
#print PolymerGas.Point.decision_step
#print axioms PolymerGas.Point.decision_step

#check PolymerGas.Point.decision_count
#print PolymerGas.Point.decision_count
#print axioms PolymerGas.Point.decision_count

#check PolymerGas.Point.choose_tilt
#print PolymerGas.Point.choose_tilt
#print axioms PolymerGas.Point.choose_tilt

#check PolymerGas.Point.root_location
#print PolymerGas.Point.root_location
#print axioms PolymerGas.Point.root_location

#check PolymerGas.Point.root_count_tilt
#print PolymerGas.Point.root_count_tilt
#print axioms PolymerGas.Point.root_count_tilt

#check PolymerGas.Point.scalar_live
#print PolymerGas.Point.scalar_live
#print axioms PolymerGas.Point.scalar_live

#check PolymerGas.Point.scalar_path
#print PolymerGas.Point.scalar_path
#print axioms PolymerGas.Point.scalar_path

#check PolymerGas.Point.scalar_size
#print PolymerGas.Point.scalar_size
#print axioms PolymerGas.Point.scalar_size

#check PolymerGas.Point.tile_positive
#print PolymerGas.Point.tile_positive
#print axioms PolymerGas.Point.tile_positive

#check PolymerGas.Point.face_only_card
#print PolymerGas.Point.face_only_card
#print axioms PolymerGas.Point.face_only_card

#check PolymerGas.Point.pure_rate_bound
#print PolymerGas.Point.pure_rate_bound
#print axioms PolymerGas.Point.pure_rate_bound

#check PolymerGas.Point.face_roots
#print PolymerGas.Point.face_roots
#print axioms PolymerGas.Point.face_roots

#check PolymerGas.Point.footprint_eq
#print PolymerGas.Point.footprint_eq
#print axioms PolymerGas.Point.footprint_eq

#check PolymerGas.Point.footprint_card
#print PolymerGas.Point.footprint_card
#print axioms PolymerGas.Point.footprint_card

#check PolymerGas.Point.core_card
#print PolymerGas.Point.core_card
#print axioms PolymerGas.Point.core_card

#check PolymerGas.Point.face_leader
#print PolymerGas.Point.face_leader
#print axioms PolymerGas.Point.face_leader

#check PolymerGas.Point.reached_neighbor
#print PolymerGas.Point.reached_neighbor
#print axioms PolymerGas.Point.reached_neighbor

#check PolymerGas.Point.link_seen
#print PolymerGas.Point.link_seen
#print axioms PolymerGas.Point.link_seen

#check PolymerGas.Point.tile_seen
#print PolymerGas.Point.tile_seen
#print axioms PolymerGas.Point.tile_seen

#check PolymerGas.Point.cost_pos
#print PolymerGas.Point.cost_pos
#print axioms PolymerGas.Point.cost_pos

#check PolymerGas.Point.static_bounds
#print PolymerGas.Point.static_bounds
#print axioms PolymerGas.Point.static_bounds

#check PolymerGas.Point.answer_live
#print PolymerGas.Point.answer_live
#print axioms PolymerGas.Point.answer_live

#check PolymerGas.Point.answer_label
#print PolymerGas.Point.answer_label
#print axioms PolymerGas.Point.answer_label

#check PolymerGas.Point.answer_flux
#print PolymerGas.Point.answer_flux
#print axioms PolymerGas.Point.answer_flux

#check PolymerGas.Point.cross_edge
#print PolymerGas.Point.cross_edge
#print axioms PolymerGas.Point.cross_edge

#check PolymerGas.Point.endpoint_meet
#print PolymerGas.Point.endpoint_meet
#print axioms PolymerGas.Point.endpoint_meet

#check PolymerGas.Point.ratio_strict
#print PolymerGas.Point.ratio_strict
#print axioms PolymerGas.Point.ratio_strict

#check PolymerGas.Point.tilt_range
#print PolymerGas.Point.tilt_range
#print axioms PolymerGas.Point.tilt_range

#check PolymerGas.Point.eta_power
#print PolymerGas.Point.eta_power
#print axioms PolymerGas.Point.eta_power

#check PolymerGas.Point.vertex_decay
#print PolymerGas.Point.vertex_decay
#print axioms PolymerGas.Point.vertex_decay

#check PolymerGas.Point.axis_spec
#print PolymerGas.Point.axis_spec
#print axioms PolymerGas.Point.axis_spec

#check PolymerGas.Point.tip_cases
#print PolymerGas.Point.tip_cases
#print axioms PolymerGas.Point.tip_cases

#check PolymerGas.Point.mem_footprint
#print PolymerGas.Point.mem_footprint
#print axioms PolymerGas.Point.mem_footprint

#check PolymerGas.Point.image_root_count
#print PolymerGas.Point.image_root_count
#print axioms PolymerGas.Point.image_root_count

#check PolymerGas.Point.one_profile
#print PolymerGas.Point.one_profile
#print axioms PolymerGas.Point.one_profile

#check PolymerGas.Point.profile_mass
#print PolymerGas.Point.profile_mass
#print axioms PolymerGas.Point.profile_mass

#check PolymerGas.Point.queries_card
#print PolymerGas.Point.queries_card
#print axioms PolymerGas.Point.queries_card

#check PolymerGas.Point.query_neighbor
#print PolymerGas.Point.query_neighbor
#print axioms PolymerGas.Point.query_neighbor

#check PolymerGas.Point.source_ratio
#print PolymerGas.Point.source_ratio
#print axioms PolymerGas.Point.source_ratio

#check PolymerGas.Point.prefactor_pos
#print PolymerGas.Point.prefactor_pos
#print axioms PolymerGas.Point.prefactor_pos

#check PolymerGas.Point.source_limit_pos
#print PolymerGas.Point.source_limit_pos
#print axioms PolymerGas.Point.source_limit_pos

#check PolymerGas.Point.source_bounds
#print PolymerGas.Point.source_bounds
#print axioms PolymerGas.Point.source_bounds

#check PolymerGas.Point.mark_ne_label
#print PolymerGas.Point.mark_ne_label
#print axioms PolymerGas.Point.mark_ne_label

#check PolymerGas.Point.profile_live
#print PolymerGas.Point.profile_live
#print axioms PolymerGas.Point.profile_live

#check PolymerGas.Point.read_root
#print PolymerGas.Point.read_root
#print axioms PolymerGas.Point.read_root

#check PolymerGas.Point.common_step
#print PolymerGas.Point.common_step
#print axioms PolymerGas.Point.common_step

#check PolymerGas.Point.common_path
#print PolymerGas.Point.common_path
#print axioms PolymerGas.Point.common_path

#check PolymerGas.Point.profile_unique
#print PolymerGas.Point.profile_unique
#print axioms PolymerGas.Point.profile_unique

#check PolymerGas.Point.profile_separates
#print PolymerGas.Point.profile_separates
#print axioms PolymerGas.Point.profile_separates

#check PolymerGas.Point.within_le
#print PolymerGas.Point.within_le
#print axioms PolymerGas.Point.within_le

#check PolymerGas.Point.varies_pos
#print PolymerGas.Point.varies_pos
#print axioms PolymerGas.Point.varies_pos

#check PolymerGas.Point.within_no
#print PolymerGas.Point.within_no
#print axioms PolymerGas.Point.within_no

#check PolymerGas.Point.within_yes
#print PolymerGas.Point.within_yes
#print axioms PolymerGas.Point.within_yes

#check PolymerGas.Point.profile_count_exact
#print PolymerGas.Point.profile_count_exact
#print axioms PolymerGas.Point.profile_count_exact

#check PolymerGas.Point.point_root_count
#print PolymerGas.Point.point_root_count
#print axioms PolymerGas.Point.point_root_count

#check PolymerGas.Point.point_roots
#print PolymerGas.Point.point_roots
#print axioms PolymerGas.Point.point_roots

#check PolymerGas.Point.nonuniform_roots
#print PolymerGas.Point.nonuniform_roots
#print axioms PolymerGas.Point.nonuniform_roots

#check PolymerGas.Point.site_card
#print PolymerGas.Point.site_card
#print axioms PolymerGas.Point.site_card

#check PolymerGas.Point.large_total
#print PolymerGas.Point.large_total
#print axioms PolymerGas.Point.large_total

#check PolymerGas.Point.volume_tail_zero
#print PolymerGas.Point.volume_tail_zero
#print axioms PolymerGas.Point.volume_tail_zero

#check PolymerGas.Point.geometric_fibers
#print PolymerGas.Point.geometric_fibers
#print axioms PolymerGas.Point.geometric_fibers

#check PolymerGas.Point.three_rates
#print PolymerGas.Point.three_rates
#print axioms PolymerGas.Point.three_rates

#check PolymerGas.Point.static_edge
#print PolymerGas.Point.static_edge
#print axioms PolymerGas.Point.static_edge

#check PolymerGas.Point.static_powers
#print PolymerGas.Point.static_powers
#print axioms PolymerGas.Point.static_powers

#check PolymerGas.Point.static_constant
#print PolymerGas.Point.static_constant
#print axioms PolymerGas.Point.static_constant

#check PolymerGas.Point.static_reach
#print PolymerGas.Point.static_reach
#print axioms PolymerGas.Point.static_reach

#check PolymerGas.Point.static_no_faces
#print PolymerGas.Point.static_no_faces
#print axioms PolymerGas.Point.static_no_faces

#check PolymerGas.Point.static_unique
#print PolymerGas.Point.static_unique
#print axioms PolymerGas.Point.static_unique

#check PolymerGas.Point.static_mass
#print PolymerGas.Point.static_mass
#print axioms PolymerGas.Point.static_mass

#check PolymerGas.Point.static_weight
#print PolymerGas.Point.static_weight
#print axioms PolymerGas.Point.static_weight

#check PolymerGas.Point.separates_swap
#print PolymerGas.Point.separates_swap
#print axioms PolymerGas.Point.separates_swap

#check PolymerGas.Point.separates_fiber
#print PolymerGas.Point.separates_fiber
#print axioms PolymerGas.Point.separates_fiber

#check PolymerGas.Point.within_subset
#print PolymerGas.Point.within_subset
#print axioms PolymerGas.Point.within_subset

#check PolymerGas.Point.successes_remove
#print PolymerGas.Point.successes_remove
#print axioms PolymerGas.Point.successes_remove

#check PolymerGas.Point.cold_limit
#print PolymerGas.Point.cold_limit
#print axioms PolymerGas.Point.cold_limit

#check PolymerGas.Point.allowed_interval
#print PolymerGas.Point.allowed_interval
#print axioms PolymerGas.Point.allowed_interval

#check PolymerGas.Point.cold_region
#print PolymerGas.Point.cold_region
#print axioms PolymerGas.Point.cold_region

#check PolymerGas.Point.factor_split
#print PolymerGas.Point.factor_split
#print axioms PolymerGas.Point.factor_split

#check PolymerGas.Point.rate_identity
#print PolymerGas.Point.rate_identity
#print axioms PolymerGas.Point.rate_identity

#check PolymerGas.Point.tilted_cost
#print PolymerGas.Point.tilted_cost
#print axioms PolymerGas.Point.tilted_cost

#check PolymerGas.Point.vertex_empty
#print PolymerGas.Point.vertex_empty
#print axioms PolymerGas.Point.vertex_empty

#check PolymerGas.Point.constant_nonzero
#print PolymerGas.Point.constant_nonzero
#print axioms PolymerGas.Point.constant_nonzero

#check PolymerGas.Point.uniform_counts
#print PolymerGas.Point.uniform_counts
#print axioms PolymerGas.Point.uniform_counts

#check PolymerGas.Point.uniform_card
#print PolymerGas.Point.uniform_card
#print axioms PolymerGas.Point.uniform_card

#check PolymerGas.Point.uniform_roots
#print PolymerGas.Point.uniform_roots
#print axioms PolymerGas.Point.uniform_roots

#check PolymerGas.Point.large_discount
#print PolymerGas.Point.large_discount
#print axioms PolymerGas.Point.large_discount

#check PolymerGas.Point.point_large_bound
#print PolymerGas.Point.point_large_bound
#print axioms PolymerGas.Point.point_large_bound

#check PolymerGas.Point.weight_fixed
#print PolymerGas.Point.weight_fixed
#print axioms PolymerGas.Point.weight_fixed

#check PolymerGas.Point.weighted_profile
#print PolymerGas.Point.weighted_profile
#print axioms PolymerGas.Point.weighted_profile

open Cubical Gas Filter

-- Two query slots, one colored success. No successes means one possible record.
example : records Bool 2 1 = 4 := by simp [records]
example (n : ℕ) : records (ZMod 4) n 0 = 1 := by simp [records]
example : (Finset.univ : Finset Bool).card ≤ 0 + Fintype.card Bool * 1 := by
  apply answer_count _ (fun x => some x)
  · simp
  · intro a
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact (Option.some.inj (Finset.mem_filter.mp hx).2).trans
      (Option.some.inj (Finset.mem_filter.mp hy).2).symm

example {I : Type} [Fintype I] [DecidableEq I] (G : Contact I) (r i : I)
    {Δ : ℕ} (h : G.DegreeLE Δ) : (queries G r {i}).card ≤ Δ + 1 := by
  simpa using queries_card G h r {i}

-- The graph is reflexive. The degree and query lengths exclude self-contact.
example (a : Vtx 3 1) : (spatialGraph 3 1).meet (.inl a) (.inl a) :=
  (spatialGraph 3 1).self _

example (a : Vtx 3 1) (c : Tile 3 1) : ¬ (spatialGraph 3 1).meet (.inl a) (.inr (.inr c)) :=
  vertex_face a c

example (b : Link 3 1) : tip b 0 = tip b 1 := by
  rw [show (1:ZMod 1) = 0 by decide]

example (r : TorusSite 3 2) (z : Profile 4 3 2) {v k n : ℕ} (h : RootProfile r v k n z) :
    (successes (linkSurvey r) z).card = k ∧ (successes (tileSurvey r) z).card = n := by
  rw [link_successes h,tile_successes h]
  exact ⟨h.edges,h.faces⟩

example (b : Link 3 2) (z : Profile 4 3 2) (h : RootProfile (.inr (.inl b)) 0 1 0 z) :
    b ∈ successes (linkSurvey (.inr (.inl b))) z := by
  rw [link_successes h]
  exact (mem_footprint z _).mp h.rooted.1

example (c : Tile 3 2) (z : Profile 4 3 2) (h : RootProfile (.inr (.inr c)) 0 0 1 z) :
    z.tile c ≠ 0 := (mem_footprint z _).mp h.rooted.1

example (a : Vtx 3 2) (z : Profile 4 3 2) (h : RootProfile (.inl a) 8 0 0 z) :
    rootValue z (.inl a) ≠ 0 := (mem_footprint z _).mp h.rooted.1

example (v Δ : ℕ) : rootCount 4 Δ v 0 0 = 8 := by simp [rootCount]
example : rootCount 4 2 0 1 0 = 1536 := by decide

example (r : TorusSite 3 2) (x : TorusField 4 3 2) (h : AtRoot r x)
    (he : linkCount x = 0) (hv : vertexCount x ≠ 0) :
    vertexCount x = 8 ∧ tileCount x = 0 := uniform_counts h he hv

-- Large depends only on active edges and faces.
example (x : TorusField 4 3 16) (he : linkCount x = 0) (hf : tileCount x = 1) : ¬ Large x := by
  simp [Large,he,hf]

example (x : TorusField 4 3 16) (he : linkCount x = 1) (hf : tileCount x = 1) : Large x := by
  simp [Large,he,hf]

example : Fintype.card (TorusSite 3 2) = 56 := by rw [site_card]; rfl

example : 0 < vertexQ (1/2) ∧ vertexQ (1/2) < 1 :=
  vertex_decay (by norm_num) (by norm_num)

example : 0 < eta 3 (1/2) ∧ (1+eta 3 (1/2))^3 = tilt (1/2) :=
  eta_power (by norm_num) (by norm_num) (by decide)

example : edgeU 4 8 3 (1/2) (1/4) 0 = 0 := by simp [edgeU,edgeRate,edgePenalty]

example (b c : ℝ) : Tendsto (fun L => volumeTail 3 L b c) atTop (nhds 0) :=
  volume_tail_zero 3 b c

example (Δ : ℕ) (hd : 0 < Δ) :
    ∀ᶠ β : ℝ in atTop, ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 ≤ s → s < ε →
      Hybrid 4 Δ 3 (ratio 4 β 1) (Real.exp (-β*1)) (Real.exp (β*s)-1) :=
  cold_region 4 le_rfl hd zero_lt_one zero_lt_one

end
