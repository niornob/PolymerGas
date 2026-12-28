import PolymerGas

open PolymerGas PolymerGas.Point
open scoped Classical
noncomputable section

#check PolymerGas.Point.Data
#check PolymerGas.Point.readField
#check PolymerGas.Point.Powers
#check PolymerGas.Point.aggregate
#check PolymerGas.Point.fixedWeight
#check PolymerGas.Point.grouped
#check PolymerGas.Point.noRows
#check PolymerGas.Point.unconstrained
#check PolymerGas.Point.Compatible
#check PolymerGas.Point.components
#print PolymerGas.Point.components
#print axioms PolymerGas.Point.components
#check PolymerGas.Point.CliqueOn
#check PolymerGas.Point.starRegion
#check PolymerGas.Point.mix
#check PolymerGas.Point.exchange
#print PolymerGas.Point.exchange
#print axioms PolymerGas.Point.exchange
#check PolymerGas.Point.fieldWeight
#check PolymerGas.Point.globalPhase
#check PolymerGas.Point.suits
#check PolymerGas.Point.Fits
#check PolymerGas.Point.starAt
#check PolymerGas.Point.histories
#print PolymerGas.Point.histories
#print axioms PolymerGas.Point.histories
#check PolymerGas.Point.active
#check PolymerGas.Point.occupied
#check PolymerGas.Point.touched
#check PolymerGas.Point.starTerm
#check PolymerGas.Point.edgeTerm
#check PolymerGas.Point.Mark
#check PolymerGas.Point.Field
#check PolymerGas.Point.markOk
#check PolymerGas.Point.labels
#check PolymerGas.Point.flux
#check PolymerGas.Point.powersOf
#check PolymerGas.Point.edgesOf
#check PolymerGas.Point.encode
#check PolymerGas.Point.Legal
#check PolymerGas.Point.edgePhase
#check PolymerGas.Point.Site
#check PolymerGas.Point.atEdge
#check PolymerGas.Point.atVertex
#check PolymerGas.Point.atCube
#check PolymerGas.Point.atFace
#check PolymerGas.Point.LocalGraph
#check PolymerGas.Point.TorusSite
#check PolymerGas.Point.covers
#check PolymerGas.Point.spatialGraph
#check PolymerGas.Point.quiet

#check PolymerGas.Point.absorb_faces
#print PolymerGas.Point.absorb_faces
#print axioms PolymerGas.Point.absorb_faces

#check PolymerGas.Point.read_injective
#print PolymerGas.Point.read_injective
#print axioms PolymerGas.Point.read_injective

#check PolymerGas.Point.encode_powers
#print PolymerGas.Point.encode_powers
#print axioms PolymerGas.Point.encode_powers

#check PolymerGas.Point.grouped_support
#print PolymerGas.Point.grouped_support
#print axioms PolymerGas.Point.grouped_support

#check PolymerGas.Point.admissible
#print PolymerGas.Point.admissible
#print axioms PolymerGas.Point.admissible

#check PolymerGas.Point.grouped_norm
#print PolymerGas.Point.grouped_norm
#print axioms PolymerGas.Point.grouped_norm

#check PolymerGas.Point.sum_powers
#print PolymerGas.Point.sum_powers
#print axioms PolymerGas.Point.sum_powers

#check PolymerGas.Point.grouped_trace
#print PolymerGas.Point.grouped_trace
#print axioms PolymerGas.Point.grouped_trace

#check PolymerGas.Point.legal_add
#print PolymerGas.Point.legal_add
#print axioms PolymerGas.Point.legal_add

#check PolymerGas.Point.legal_union
#print PolymerGas.Point.legal_union
#print axioms PolymerGas.Point.legal_union

#check PolymerGas.Point.no_rows_local
#print PolymerGas.Point.no_rows_local
#print axioms PolymerGas.Point.no_rows_local

#check PolymerGas.Point.vertex_budget
#print PolymerGas.Point.vertex_budget
#print axioms PolymerGas.Point.vertex_budget

#check PolymerGas.Point.edge_budget
#print PolymerGas.Point.edge_budget
#print axioms PolymerGas.Point.edge_budget

#check PolymerGas.Point.class_grouped
#print PolymerGas.Point.class_grouped
#print axioms PolymerGas.Point.class_grouped

#check PolymerGas.Point.class_bound
#print PolymerGas.Point.class_bound
#print axioms PolymerGas.Point.class_bound

#check PolymerGas.Point.piece_on
#print PolymerGas.Point.piece_on
#print axioms PolymerGas.Point.piece_on

#check PolymerGas.Point.piece_test
#print PolymerGas.Point.piece_test
#print axioms PolymerGas.Point.piece_test

#check PolymerGas.Point.constrained_product
#print PolymerGas.Point.constrained_product
#print axioms PolymerGas.Point.constrained_product

#check PolymerGas.Point.endpoint_activity
#print PolymerGas.Point.endpoint_activity
#print axioms PolymerGas.Point.endpoint_activity

#check PolymerGas.Point.mix_stars
#print PolymerGas.Point.mix_stars
#print axioms PolymerGas.Point.mix_stars

#check PolymerGas.Point.mix_edges
#print PolymerGas.Point.mix_edges
#print axioms PolymerGas.Point.mix_edges

#check PolymerGas.Point.mix_twice
#print PolymerGas.Point.mix_twice
#print axioms PolymerGas.Point.mix_twice

#check PolymerGas.Point.region_clear
#print PolymerGas.Point.region_clear
#print axioms PolymerGas.Point.region_clear

#check PolymerGas.Point.separated_weight
#print PolymerGas.Point.separated_weight
#print axioms PolymerGas.Point.separated_weight

#check PolymerGas.Point.family_weight
#print PolymerGas.Point.family_weight
#print axioms PolymerGas.Point.family_weight

#check PolymerGas.Point.component_trace
#print PolymerGas.Point.component_trace
#print axioms PolymerGas.Point.component_trace

#check PolymerGas.Point.legal_trace
#print PolymerGas.Point.legal_trace
#print axioms PolymerGas.Point.legal_trace

#check PolymerGas.Point.family_trace
#print PolymerGas.Point.family_trace
#print axioms PolymerGas.Point.family_trace

#check PolymerGas.Point.global_norm
#print PolymerGas.Point.global_norm
#print axioms PolymerGas.Point.global_norm

#check PolymerGas.Point.torus_fan
#print PolymerGas.Point.torus_fan
#print axioms PolymerGas.Point.torus_fan

#check PolymerGas.Point.suits_zero
#print PolymerGas.Point.suits_zero
#print axioms PolymerGas.Point.suits_zero

#check PolymerGas.Point.fits_iff
#print PolymerGas.Point.fits_iff
#print axioms PolymerGas.Point.fits_iff

#check PolymerGas.Point.field_sum
#print PolymerGas.Point.field_sum
#print axioms PolymerGas.Point.field_sum

#check PolymerGas.Point.charge_at
#print PolymerGas.Point.charge_at
#print axioms PolymerGas.Point.charge_at

#check PolymerGas.Point.xi_at
#print PolymerGas.Point.xi_at
#print axioms PolymerGas.Point.xi_at

#check PolymerGas.Point.nu_at
#print PolymerGas.Point.nu_at
#print axioms PolymerGas.Point.nu_at

#check PolymerGas.Point.mem_active
#print PolymerGas.Point.mem_active
#print axioms PolymerGas.Point.mem_active

#check PolymerGas.Point.outside_active
#print PolymerGas.Point.outside_active
#print axioms PolymerGas.Point.outside_active

#check PolymerGas.Point.untouched_iff
#print PolymerGas.Point.untouched_iff
#print axioms PolymerGas.Point.untouched_iff

#check PolymerGas.Point.stars_bound
#print PolymerGas.Point.stars_bound
#print axioms PolymerGas.Point.stars_bound

#check PolymerGas.Point.edges_bound
#print PolymerGas.Point.edges_bound
#print axioms PolymerGas.Point.edges_bound

#check PolymerGas.Point.independent_sum
#print PolymerGas.Point.independent_sum
#print axioms PolymerGas.Point.independent_sum

#check PolymerGas.Point.mark_zero
#print PolymerGas.Point.mark_zero
#print axioms PolymerGas.Point.mark_zero

#check PolymerGas.Point.encode_ok
#print PolymerGas.Point.encode_ok
#print axioms PolymerGas.Point.encode_ok

#check PolymerGas.Point.encode_edges
#print PolymerGas.Point.encode_edges
#print axioms PolymerGas.Point.encode_edges

#check PolymerGas.Point.encode_recover
#print PolymerGas.Point.encode_recover
#print axioms PolymerGas.Point.encode_recover

#check PolymerGas.Point.fits_pair
#print PolymerGas.Point.fits_pair
#print axioms PolymerGas.Point.fits_pair

#check PolymerGas.Point.fits_mix
#print PolymerGas.Point.fits_mix
#print axioms PolymerGas.Point.fits_mix

#check PolymerGas.Point.inactive_phase
#print PolymerGas.Point.inactive_phase
#print axioms PolymerGas.Point.inactive_phase

#check PolymerGas.Point.ordering_edges
#print PolymerGas.Point.ordering_edges
#print axioms PolymerGas.Point.ordering_edges

#check PolymerGas.Point.phase_local
#print PolymerGas.Point.phase_local
#print axioms PolymerGas.Point.phase_local

#check PolymerGas.Point.drift_local
#print PolymerGas.Point.drift_local
#print axioms PolymerGas.Point.drift_local

#check PolymerGas.Point.equal_endpoints
#print PolymerGas.Point.equal_endpoints
#print axioms PolymerGas.Point.equal_endpoints

#check PolymerGas.Point.inactive_equal
#print PolymerGas.Point.inactive_equal
#print axioms PolymerGas.Point.inactive_equal

#check PolymerGas.Point.legal_zero
#print PolymerGas.Point.legal_zero
#print axioms PolymerGas.Point.legal_zero

#check PolymerGas.Point.piece_legal
#print PolymerGas.Point.piece_legal
#print axioms PolymerGas.Point.piece_legal

#check PolymerGas.Point.covered_clique
#print PolymerGas.Point.covered_clique
#print axioms PolymerGas.Point.covered_clique

#check PolymerGas.Point.spatial_local
#print PolymerGas.Point.spatial_local
#print axioms PolymerGas.Point.spatial_local

#check PolymerGas.Point.star_term_nonneg
#print PolymerGas.Point.star_term_nonneg
#print axioms PolymerGas.Point.star_term_nonneg

#check PolymerGas.Point.edge_term_nonneg
#print PolymerGas.Point.edge_term_nonneg
#print axioms PolymerGas.Point.edge_term_nonneg

#check PolymerGas.Point.fixed_bound
#print PolymerGas.Point.fixed_bound
#print axioms PolymerGas.Point.fixed_bound

#check PolymerGas.Point.support_bound
#print PolymerGas.Point.support_bound
#print axioms PolymerGas.Point.support_bound

#check PolymerGas.Point.swap_face
#print PolymerGas.Point.swap_face
#print axioms PolymerGas.Point.swap_face

#check PolymerGas.Point.empty_of_zero
#print PolymerGas.Point.empty_of_zero
#print axioms PolymerGas.Point.empty_of_zero

#check PolymerGas.Point.phase_empty
#print PolymerGas.Point.phase_empty
#print axioms PolymerGas.Point.phase_empty

#check PolymerGas.Point.swap_phase
#print PolymerGas.Point.swap_phase
#print axioms PolymerGas.Point.swap_phase

#check PolymerGas.Point.ordering_all
#print PolymerGas.Point.ordering_all
#print axioms PolymerGas.Point.ordering_all

#check PolymerGas.Point.swap_weight
#print PolymerGas.Point.swap_weight
#print axioms PolymerGas.Point.swap_weight

#check PolymerGas.Point.pair_weight
#print PolymerGas.Point.pair_weight
#print axioms PolymerGas.Point.pair_weight

#check PolymerGas.Point.prod_cap
#print PolymerGas.Point.prod_cap
#print axioms PolymerGas.Point.prod_cap

#check PolymerGas.Point.touched_card
#print PolymerGas.Point.touched_card
#print axioms PolymerGas.Point.touched_card

#check PolymerGas.Point.face_budget
#print PolymerGas.Point.face_budget
#print axioms PolymerGas.Point.face_budget

#check PolymerGas.Point.quiet_star
#print PolymerGas.Point.quiet_star
#print axioms PolymerGas.Point.quiet_star

#check PolymerGas.Point.quiet_weight
#print PolymerGas.Point.quiet_weight
#print axioms PolymerGas.Point.quiet_weight

#check PolymerGas.Point.vacuum
#print PolymerGas.Point.vacuum
#print axioms PolymerGas.Point.vacuum

open Quantum Cubical

-- Empty products, strict loss when no occupied faces remain, and the one-dimensional fan.
example (P : Empty → Bool → Prop) (w : Empty → Bool → ℝ) :
    (∑ a : Empty → Bool, if ∀ i, P i (a i) then ∏ i, w i (a i) else 0) = 1 := by
  rw [constrained_product]
  simp

example (q u x : ℝ) (hq : 0 ≤ q) (hu : 0 ≤ u) (hx : 0 < x) (h : x ≤ 1) :
    q^2 * u^0 * x^3 ≤ q^2 * (u * (x^4)⁻¹)^0 * x^3 := by
  simpa only [Nat.mul_zero,Nat.sub_zero] using absorb_faces hq hu hx h 2 0 3 4

example : (1:ℝ)^0 * 1^1 * (1/2:ℝ)^(0-2*1:ℕ) <
    (1:ℝ)^0 * (1 * ((1/2:ℝ)^2)⁻¹)^1 * (1/2:ℝ)^0 := by norm_num

example (b : (torus (ZMod 4) 1 1).cell ((0:ℤ)+1)) :
    (Finset.univ.filter fun c => (torus (ZMod 4) 1 1).bd ((0:ℤ)+1) b c ≠ 0).card = 0 :=
  Nat.eq_zero_of_le_zero (torus_fan b)

-- Both ways that nonempty source histories can have zero net power.
example : let z : EdgeHistory 4 1 := Sum.elim (fun _ => some 0) (fun _ => none)
    z ≠ emptyHistory (Slots 1) 4 ∧ shiftPower z = 0 ∧ clockPower z = 0 := by
  dsimp only
  constructor
  · intro h
    have hh : some (0 : ZMod 4) = none := congrFun h (.inl 0)
    cases hh
  · simp [shiftPower,clockPower,power]

example : let z : EdgeHistory 4 2 :=
      Sum.elim (fun i => some (if i = 0 then 1 else 3)) (fun _ => none)
    z ≠ emptyHistory (Slots 2) 4 ∧ shiftPower z = 0 ∧ clockPower z = 0 := by
  dsimp only
  constructor
  · intro h
    have hh : some (1 : ZMod 4) = none := congrFun h (.inl 0)
    cases hh
  · have hs : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
    simp [shiftPower,clockPower,power,hs,show (1:ZMod 2) ≠ 0 by decide]
    decide

example (X : Cellular (ZMod 4)) (b : X.cell ((0:ℤ)+1)) :
    edgesOf X (encode X 0 {b} 0 (0,0)) = {b} := encode_edges X _ _ _ _

example (X : Cellular (ZMod 4)) :
    fieldWeight X 0 0 0 0 0 1 0 = 1 := vacuum X 0 0 0 0 0 1 le_rfl (fun _ => le_rfl)

example (X : Cellular (ZMod 4)) (u v : ZMod 2 → Layer X) (x : Point.Field X) :
    mix X x (mix X x u v) (mix X x v u) = u := mix_twice X x u v

example : LocalGraph (torus (ZMod 4) 3 1) (spatialGraph 3 1) := spatial_local 4 3 1

example (X : Cellular (ZMod 4)) (G : Gas.Contact (Point.Site X)) (h : LocalGraph X G)
    (x : Point.Field X) (a : X.cell 0) (b e : X.cell ((0:ℤ)+1))
    (hb : X.bd 0 a b ≠ 0) (he : X.bd 0 a e ≠ 0)
    (hx : x (.inr (.inl b)) ≠ 0) (hy : x (.inr (.inl e)) ≠ 0) :
    G.Reach x (.inr (.inl b)) (.inr (.inl e)) :=
  Relation.ReflTransGen.single ⟨hx,hy,h.boundary a _ _ hb he⟩

example (X : Cellular (ZMod 4)) (G : Gas.Contact (Point.Site X)) (h : LocalGraph X G)
    (s : Compatible X G) : components X h ((components X h).symm s) = s :=
  (components X h).apply_symm_apply _

example (X : Cellular (ZMod 4)) (G : Gas.Contact (Point.Site X)) (h : LocalGraph X G)
    (x y : Point.Field X) (ha : G.Apart x y) (β : ℝ) (hb : 0 ≤ β) :
    fieldWeight X β 0 0 0 0 2 (x+y) = fieldWeight X β 0 0 0 0 2 x * fieldWeight X β 0 0 0 0 2 y :=
  separated_weight X β 0 0 0 0 2 hb (fun _ => le_rfl) h ha

example (X : Cellular (ZMod 4)) : globalPhase X 0 = 1 := by
  change fiberTrace X 0 0 0 0 0 = 1
  rw [fiber_filling X 0 0 0 0 0 (LinearMap.mem_range.mpr ⟨0,map_zero _⟩)
    (by simp) 0 (map_zero _),dotProduct_zero,AddChar.map_zero_eq_one]

example (X : Cellular (ZMod 4)) (S : Finset (Point.Field X))
    (hS : ∀ x ∈ S, Legal X x)
    (b : X.cell ((0:ℤ)+1)) (hE : ∀ x ∈ S, edgesOf X x = {b})
    (hl : ∀ x ∈ S, labels X x = 0) (hσ : ∀ x ∈ S, flux X x = 0) :
    (∑ x ∈ S, ‖fieldWeight X 1 0 0 0 0 1 x‖) = 0 := by
  have hc : ∀ e, (Finset.univ.filter fun c => X.bd ((0:ℤ)+1) e c ≠ 0).card ≤
      Fintype.card (X.cell ((0:ℤ)+1+1)) := fun _ => Finset.card_le_univ _
  have h := class_bound X 1 0 0 0 0 0 {b} 0 1 S hS hl hE hσ (A := 0) (B := 0) (s := 0)
    zero_le_one le_rfl le_rfl (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => rfl) (fun _ => rfl) (by simp) hc
  exact le_antisymm (by simpa using h) (by positivity)

end
