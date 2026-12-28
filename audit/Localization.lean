import PolymerGas

open PolymerGas PolymerGas.Cubical

/- ShortPath -/
#print Cubical.Steps
#print Cubical.sites
#check Cubical.mem_sites
#print Cubical.mem_sites
#print axioms Cubical.mem_sites
#check Cubical.visited_paths
#print Cubical.visited_paths
#print axioms Cubical.visited_paths
#check Cubical.short_path
#print Cubical.short_path
#print axioms Cubical.short_path
#print Cubical.Nearby
#check Cubical.lift_steps
#print Cubical.lift_steps
#print axioms Cubical.lift_steps

/- Neighbor -/
#check Cubical.face_step
#print Cubical.face_step
#print axioms Cubical.face_step
#check Cubical.contact_step
#print Cubical.contact_step
#print axioms Cubical.contact_step

/- Centered -/
#print Cubical.centered
#check Cubical.centered_edge
#print Cubical.centered_edge
#print axioms Cubical.centered_edge

/- ReachMap -/
#check Cubical.reach_map
#print Cubical.reach_map
#print axioms Cubical.reach_map
#check Cubical.connected_retract
#print Cubical.connected_retract
#print axioms Cubical.connected_retract

/- Localization -/
#print Cubical.around
#check Cubical.around_width
#print Cubical.around_width
#print axioms Cubical.around_width
#check Cubical.lift_reach
#print Cubical.lift_reach
#print axioms Cubical.lift_reach
#check Cubical.localize
#print Cubical.localize
#print axioms Cubical.localize
#check Cubical.small_width
#print Cubical.small_width
#print axioms Cubical.small_width

/- Grid -/
#print Cubical.Grid
#print Cubical.primalGrid
#print Cubical.orientedGrid
#print Cubical.Grid.region
#print Cubical.Grid.touch
#check Cubical.Grid.rows
#print Cubical.Grid.rows
#print axioms Cubical.Grid.rows

/- SpatialLocal -/
#check Cubical.Grid.spatial_support
#print Cubical.Grid.spatial_support
#print axioms Cubical.Grid.spatial_support
#print Cubical.Grid.Component
#check Cubical.Grid.spatial_filling
#print Cubical.Grid.spatial_filling
#print axioms Cubical.Grid.spatial_filling
#check Cubical.Grid.piece_filling
#print Cubical.Grid.piece_filling
#print axioms Cubical.Grid.piece_filling
#print Cubical.Grid.correction
#check Cubical.Grid.correction_small
#print Cubical.Grid.correction_small
#print axioms Cubical.Grid.correction_small
#check Cubical.Grid.correction_large
#print Cubical.Grid.correction_large
#print axioms Cubical.Grid.correction_large

/- Corrected -/
#print Cubical.Grid.totalCorrection
#check Cubical.Grid.residual
#print Cubical.Grid.residual
#print axioms Cubical.Grid.residual
#check Cubical.Grid.correct_all
#print Cubical.Grid.correct_all
#print axioms Cubical.Grid.correct_all

/- BlockSite -/
#print Cubical.Site
#print Cubical.block
#print Cubical.space
#print Cubical.horizontal
#check Cubical.Nearby.flip
#print Cubical.Nearby.flip
#print axioms Cubical.Nearby.flip
#print Cubical.blockContact
#print Cubical.Covers
#check Cubical.Covers.contact
#print Cubical.Covers.contact
#print axioms Cubical.Covers.contact
#print Cubical.Keep
#print Cubical.retained
#check Cubical.retained_ne
#print Cubical.retained_ne
#print axioms Cubical.retained_ne
#check Cubical.retained_cover
#print Cubical.retained_cover
#print axioms Cubical.retained_cover
#check Cubical.retained_connected
#print Cubical.retained_connected
#print axioms Cubical.retained_connected

/- BlockLocal -/
#print Cubical.Window
#print Cubical.usesBlock
#print Cubical.blockCount
#print Cubical.retainedSize
#check Cubical.retained_pos
#print Cubical.retained_pos
#print axioms Cubical.retained_pos
#check Cubical.locate_blocks
#print Cubical.locate_blocks
#print axioms Cubical.locate_blocks
#check Cubical.small_blocks
#print Cubical.small_blocks
#print axioms Cubical.small_blocks

/- Omitted -/
#check Cubical.facet_form
#print Cubical.facet_form
#print axioms Cubical.facet_form
#print Cubical.facets
#check Cubical.facets_card
#print Cubical.facets_card
#print axioms Cubical.facets_card
#check Cubical.omitted_facet
#print Cubical.omitted_facet
#print axioms Cubical.omitted_facet
#print Cubical.retainedVertical
#print Cubical.omittedSites
#check Cubical.omitted_bound
#print Cubical.omitted_bound
#print axioms Cubical.omitted_bound

/- TimeBlocks -/
#print Cubical.TimeBlocks
#check Cubical.TimeBlocks.slice_exists
#print Cubical.TimeBlocks.slice_exists
#print axioms Cubical.TimeBlocks.slice_exists
#print Cubical.TimeBlocks.owner
#check Cubical.TimeBlocks.bounds
#print Cubical.TimeBlocks.bounds
#print axioms Cubical.TimeBlocks.bounds
#print Cubical.TimeBlocks.start
#check Cubical.TimeBlocks.start_val
#print Cubical.TimeBlocks.start_val
#print axioms Cubical.TimeBlocks.start_val
#check Cubical.TimeBlocks.owner_lt
#print Cubical.TimeBlocks.owner_lt
#print axioms Cubical.TimeBlocks.owner_lt
#check Cubical.TimeBlocks.owner_start
#print Cubical.TimeBlocks.owner_start
#print axioms Cubical.TimeBlocks.owner_start
#check Cubical.TimeBlocks.gap
#print Cubical.TimeBlocks.gap
#print axioms Cubical.TimeBlocks.gap
#check Cubical.TimeBlocks.cyclic_between
#print Cubical.TimeBlocks.cyclic_between
#print axioms Cubical.TimeBlocks.cyclic_between
#print Cubical.TimeBlocks.expand
#check Cubical.TimeBlocks.expand_edge
#print Cubical.TimeBlocks.expand_edge
#print axioms Cubical.TimeBlocks.expand_edge

/- Balanced -/
#print Cubical.TimeBlocks.balanced
#check Cubical.TimeBlocks.balanced_length
#print Cubical.TimeBlocks.balanced_length
#print axioms Cubical.TimeBlocks.balanced_length
#check Cubical.TimeBlocks.owner_eq
#print Cubical.TimeBlocks.owner_eq
#print axioms Cubical.TimeBlocks.owner_eq
#check Cubical.TimeBlocks.start_succ
#print Cubical.TimeBlocks.start_succ
#print axioms Cubical.TimeBlocks.start_succ
#check Cubical.TimeBlocks.owner_next
#print Cubical.TimeBlocks.owner_next
#print axioms Cubical.TimeBlocks.owner_next

/- FineTime -/
#print Cubical.slabIndex
#print Cubical.TimeBlocks.fine
#check Cubical.TimeBlocks.fine_edge
#print Cubical.TimeBlocks.fine_edge
#print axioms Cubical.TimeBlocks.fine_edge
#check Cubical.TimeBlocks.fine_vertex
#print Cubical.TimeBlocks.fine_vertex
#print axioms Cubical.TimeBlocks.fine_vertex

/- History -/
#print Cubical.Grid.address
#print Cubical.Grid.history
#check Cubical.Grid.history_ne
#print Cubical.Grid.history_ne
#print axioms Cubical.Grid.history_ne
#check Cubical.Grid.history_nonzero
#print Cubical.Grid.history_nonzero
#print axioms Cubical.Grid.history_nonzero
#print Cubical.Grid.zone
#check Cubical.Grid.zone_of_site
#print Cubical.Grid.zone_of_site
#print axioms Cubical.Grid.zone_of_site
#print Cubical.Grid.size
#check Cubical.Grid.small_zone
#print Cubical.Grid.small_zone
#print axioms Cubical.Grid.small_zone

/- BlockRows -/
#print Cubical.Incident
#check Cubical.incident_of_entry
#print Cubical.incident_of_entry
#print axioms Cubical.incident_of_entry
#print Cubical.Grid.fineContact
#print Cubical.Grid.sliceOf
#print Cubical.Grid.stamp
#check Cubical.Grid.incident_site
#print Cubical.Grid.incident_site
#print axioms Cubical.Grid.incident_site
#check Cubical.Grid.stamp_near
#print Cubical.Grid.stamp_near
#print axioms Cubical.Grid.stamp_near
#check Cubical.Grid.block_rows
#print Cubical.Grid.block_rows
#print axioms Cubical.Grid.block_rows
#check Cubical.Grid.history_connected
#print Cubical.Grid.history_connected
#print axioms Cubical.Grid.history_connected

/- SmallFilling -/
#print Cubical.Grid.BlockPolymer
#print Cubical.Grid.LocalFilling
#check Cubical.Grid.small_filling
#print Cubical.Grid.small_filling
#print axioms Cubical.Grid.small_filling
#check Cubical.Grid.small_component
#print Cubical.Grid.small_component
#print axioms Cubical.Grid.small_component

/- The side-29 path with bases 28, 0, 1 crosses the coordinate seam. -/
private def arc29 : Segment 29 := centered 28 3 (by decide)

example : arc29.start = 25 ∧ arc29.width = 8 ∧
    ((28 : ZMod 29) - arc29.start).val = 3 ∧ ((0 : ZMod 29) - arc29.start).val = 4 ∧
    ((1 : ZMod 29) - arc29.start).val = 5 ∧ arc29.edge 1 ∧ arc29.vertex 4 ∧ ¬ arc29.edge 4 := by
  unfold Segment.edge Segment.vertex
  decide

/- Moving a replacement to another block can break contact. The middle
vertical vertex meets the horizontal edge in both neighboring blocks. -/
private def e : Cell 1 5 (0+1) := ⟨(0,{0}),by simp⟩
private def v : Cell 1 5 0 := ⟨(0,∅),by simp⟩
private def H (b : ZMod 4) : Site 1 5 0 4 := .inl (b,e)
private def V : Site 1 5 0 4 := .inr (0,v)
private theorem endpoint : IsFace v.val e.val := ⟨Finset.empty_subset _,fun _ => .inl rfl⟩

example : (blockContact 1 5 0 4).meet (H 3) V ∧
    (blockContact 1 5 0 4).meet V (H 1) ∧ ¬ (blockContact 1 5 0 4).meet (H 3) (H 1) := by
  refine ⟨⟨.inr (.inl (by decide)),v.val,endpoint,IsFace.refl _⟩,
    ⟨.inr (.inl (by decide)),v.val,IsFace.refl _,endpoint⟩,?_⟩
  intro h
  have hn : ¬ Nearby (3 : ZMod 4) 1 := by unfold Nearby; decide
  exact hn h.1

example : Covers V (H 0) := ⟨rfl,endpoint⟩

/- Ten slices split as 3, 3, 2, 2. Blocks 3 and 0 straddle the cut. -/
private def T := TimeBlocks.balanced 10 4 (by decide)
private def run40 : Segment 4 := ⟨3,2,by decide⟩

example : T.cut 0 = 0 ∧ T.cut 1 = 3 ∧ T.cut 2 = 6 ∧ T.cut 3 = 8 ∧ T.cut 4 = 10 := by decide
example : T.owner 9 = 3 := T.owner_eq 9 3 (by decide) (by decide)
example : T.owner 0 = 0 := T.owner_eq 0 0 (by decide) (by decide)

example : (T.fine false run40).start = 8 ∧ (T.fine false run40).width = 5 ∧
    (T.fine false run40).vertex 3 ∧ ¬ (T.fine false run40).edge 3 ∧
    (T.fine true run40).start = 7 ∧ (T.fine true run40).edge 1 ∧
    (T.fine true run40).vertex 2 ∧ ¬ (T.fine true run40).edge 2 := by
  unfold Segment.vertex Segment.edge
  decide

private def singleTime := TimeBlocks.balanced 1 1 (by decide)
example : singleTime.owner 0 = 0 := Subsingleton.elim _ _

#check Grid.correct_all (primalGrid (ZMod 4) 3 29) (p := 0) (by decide) 3 (by decide)
#check Grid.correct_all (orientedGrid (ZMod 4) 3 29) (p := 0) (by decide) 3 (by decide)
#check Grid.small_component (primalGrid (ZMod 4) 4 29) singleTime false (p := 0)
#check Grid.small_component (orientedGrid (ZMod 4) 4 29) T true (p := 0)
private def tenBlocks := TimeBlocks.balanced 13 10 (by decide)
private abbrev P := primalGrid (ZMod 4) 4 29

example (z : P.BlockPolymer tenBlocks false (-1)) (h : P.size tenBlocks false z.val ≤ 3) :
    P.LocalFilling tenBlocks false (-1) z.val :=
  P.small_filling tenBlocks false z (by omega) (by decide) (.inr (by omega))

/- Two labels in the same block cancel on addition but still occupy a site. -/
private abbrev A := primalGrid (ZMod 4) 1 5
private def labels : Spacetime.Col (torus (ZMod 4) 1 5) 0 10
  | .inl (i,_) => if i = 0 then 1 else if i = 1 then 3 else 0
  | .inr _ => 0

example : labels (.inl (0,e)) + labels (.inl (1,e)) = 0 ∧
    A.history T false labels (H 0) ≠ 0 := by
  refine ⟨by decide,(A.history_ne T false labels (H 0)).mpr ⟨.inl (1,e),by decide,?_⟩⟩
  have he : T.owner 1 = 0 := T.owner_eq 1 0 (by decide) (by decide)
  change Sum.inl (T.owner 1,e) = H 0
  rw [he]
  rfl
