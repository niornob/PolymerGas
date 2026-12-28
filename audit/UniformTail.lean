import PolymerGas

open PolymerGas PolymerGas.Thermal
open scoped Classical
noncomputable section

#check PolymerGas.Thermal.ChainMatch
#print PolymerGas.Thermal.ChainMatch
#check PolymerGas.Thermal.CircleTuple
#print PolymerGas.Thermal.CircleTuple
#check PolymerGas.Thermal.tupleRadius
#print PolymerGas.Thermal.tupleRadius
#check PolymerGas.Thermal.occupiedBlocks
#print PolymerGas.Thermal.occupiedBlocks
#check PolymerGas.Thermal.footprint
#print PolymerGas.Thermal.footprint
#check PolymerGas.Thermal.LabelMatch
#print PolymerGas.Thermal.LabelMatch
#check PolymerGas.Thermal.TimeCover.siteMap
#print PolymerGas.Thermal.TimeCover.siteMap
#check PolymerGas.Thermal.TimeCover
#print PolymerGas.Thermal.TimeCover
#check PolymerGas.Thermal.TimeCover.ofDouble
#print PolymerGas.Thermal.TimeCover.ofDouble
#check PolymerGas.Thermal.TimeCover.cellMap
#print PolymerGas.Thermal.TimeCover.cellMap
#check PolymerGas.Thermal.timeBlock
#print PolymerGas.Thermal.timeBlock
#check PolymerGas.Thermal.InBand
#print PolymerGas.Thermal.InBand
#check PolymerGas.Thermal.tupleAnchor
#print PolymerGas.Thermal.tupleAnchor
#check PolymerGas.Thermal.admissibleTuple
#print PolymerGas.Thermal.admissibleTuple

#check PolymerGas.Thermal.ChainMatch.boundary_agree
#print PolymerGas.Thermal.ChainMatch.boundary_agree
#print axioms PolymerGas.Thermal.ChainMatch.boundary_agree

#check PolymerGas.Thermal.ChainMatch.boundary
#print PolymerGas.Thermal.ChainMatch.boundary
#print axioms PolymerGas.Thermal.ChainMatch.boundary

#check PolymerGas.Thermal.ChainMatch.closed
#print PolymerGas.Thermal.ChainMatch.closed
#print axioms PolymerGas.Thermal.ChainMatch.closed

#check PolymerGas.Thermal.cell_fiber
#print PolymerGas.Thermal.cell_fiber
#print axioms PolymerGas.Thermal.cell_fiber

#check PolymerGas.Thermal.cell_inj
#print PolymerGas.Thermal.cell_inj
#print axioms PolymerGas.Thermal.cell_inj

#check PolymerGas.Thermal.cell_lift
#print PolymerGas.Thermal.cell_lift
#print axioms PolymerGas.Thermal.cell_lift

#check PolymerGas.Thermal.ChainMatch.occupied
#print PolymerGas.Thermal.ChainMatch.occupied
#print axioms PolymerGas.Thermal.ChainMatch.occupied

#check PolymerGas.Thermal.ChainMatch.below
#print PolymerGas.Thermal.ChainMatch.below
#print axioms PolymerGas.Thermal.ChainMatch.below

#check PolymerGas.Thermal.ChainMatch.nonzero
#print PolymerGas.Thermal.ChainMatch.nonzero
#print axioms PolymerGas.Thermal.ChainMatch.nonzero

#check PolymerGas.Thermal.ChainMatch.down_unique
#print PolymerGas.Thermal.ChainMatch.down_unique
#print axioms PolymerGas.Thermal.ChainMatch.down_unique

#check PolymerGas.Thermal.ChainMatch.recenter
#print PolymerGas.Thermal.ChainMatch.recenter
#print axioms PolymerGas.Thermal.ChainMatch.recenter

#check PolymerGas.Thermal.LabelMatch.activity
#print PolymerGas.Thermal.LabelMatch.activity
#print axioms PolymerGas.Thermal.LabelMatch.activity

#check PolymerGas.Thermal.radius_fits
#print PolymerGas.Thermal.radius_fits
#print axioms PolymerGas.Thermal.radius_fits

#check PolymerGas.Thermal.tuple_at
#print PolymerGas.Thermal.tuple_at
#print axioms PolymerGas.Thermal.tuple_at

#check PolymerGas.Thermal.tuple_local
#print PolymerGas.Thermal.tuple_local
#print axioms PolymerGas.Thermal.tuple_local

#check PolymerGas.Thermal.connected_transport
#print PolymerGas.Thermal.connected_transport
#print axioms PolymerGas.Thermal.connected_transport

#check PolymerGas.Thermal.cover_tuples
#print PolymerGas.Thermal.cover_tuples
#print axioms PolymerGas.Thermal.cover_tuples

#check PolymerGas.Thermal.circle_lifts
#print PolymerGas.Thermal.circle_lifts
#print axioms PolymerGas.Thermal.circle_lifts

#check PolymerGas.Thermal.lifts_in_range
#print PolymerGas.Thermal.lifts_in_range
#print axioms PolymerGas.Thermal.lifts_in_range

#check PolymerGas.Thermal.fine_meet
#print PolymerGas.Thermal.fine_meet
#print axioms PolymerGas.Thermal.fine_meet

#check PolymerGas.Thermal.ChainMatch.connected
#print PolymerGas.Thermal.ChainMatch.connected
#print axioms PolymerGas.Thermal.ChainMatch.connected

#check PolymerGas.Thermal.ChainMatch.apart
#print PolymerGas.Thermal.ChainMatch.apart
#print axioms PolymerGas.Thermal.ChainMatch.apart

#check PolymerGas.Thermal.fine_owner
#print PolymerGas.Thermal.fine_owner
#print axioms PolymerGas.Thermal.fine_owner

#check PolymerGas.Thermal.retained_transport
#print PolymerGas.Thermal.retained_transport
#print axioms PolymerGas.Thermal.retained_transport

#check PolymerGas.Thermal.footprint_nonempty
#print PolymerGas.Thermal.footprint_nonempty
#print axioms PolymerGas.Thermal.footprint_nonempty

#check PolymerGas.Thermal.footprint_subset
#print PolymerGas.Thermal.footprint_subset
#print axioms PolymerGas.Thermal.footprint_subset

#check PolymerGas.Thermal.lift_label
#print PolymerGas.Thermal.lift_label
#print axioms PolymerGas.Thermal.lift_label

#check PolymerGas.Thermal.project_label
#print PolymerGas.Thermal.project_label
#print axioms PolymerGas.Thermal.project_label

#check PolymerGas.Thermal.ChainMatch.injective
#print PolymerGas.Thermal.ChainMatch.injective
#print axioms PolymerGas.Thermal.ChainMatch.injective

#check PolymerGas.Thermal.ChainMatch.agree
#print PolymerGas.Thermal.ChainMatch.agree
#print axioms PolymerGas.Thermal.ChainMatch.agree

#check PolymerGas.Thermal.ChainMatch.up_unique
#print PolymerGas.Thermal.ChainMatch.up_unique
#print axioms PolymerGas.Thermal.ChainMatch.up_unique

#check PolymerGas.Thermal.ChainMatch.lift_exists
#print PolymerGas.Thermal.ChainMatch.lift_exists
#print axioms PolymerGas.Thermal.ChainMatch.lift_exists

#check PolymerGas.Thermal.ChainMatch.project_exists
#print PolymerGas.Thermal.ChainMatch.project_exists
#print axioms PolymerGas.Thermal.ChainMatch.project_exists

#check PolymerGas.Thermal.LabelMatch.kernel
#print PolymerGas.Thermal.LabelMatch.kernel
#print axioms PolymerGas.Thermal.LabelMatch.kernel

#check PolymerGas.Thermal.filling_in_band
#print PolymerGas.Thermal.filling_in_band
#print axioms PolymerGas.Thermal.filling_in_band

#check PolymerGas.Thermal.match_phase
#print PolymerGas.Thermal.match_phase
#print axioms PolymerGas.Thermal.match_phase

#check PolymerGas.Thermal.ChainMatch.product_eq
#print PolymerGas.Thermal.ChainMatch.product_eq
#print axioms PolymerGas.Thermal.ChainMatch.product_eq

#check PolymerGas.Thermal.ChainMatch.dot_eq
#print PolymerGas.Thermal.ChainMatch.dot_eq
#print axioms PolymerGas.Thermal.ChainMatch.dot_eq

#check PolymerGas.Thermal.LabelMatch.on_band
#print PolymerGas.Thermal.LabelMatch.on_band
#print axioms PolymerGas.Thermal.LabelMatch.on_band

#check PolymerGas.Thermal.LabelMatch.preimage
#print PolymerGas.Thermal.LabelMatch.preimage
#print axioms PolymerGas.Thermal.LabelMatch.preimage

#check PolymerGas.Thermal.LabelMatch.lower
#print PolymerGas.Thermal.LabelMatch.lower
#print axioms PolymerGas.Thermal.LabelMatch.lower

#check PolymerGas.Thermal.LabelMatch.upper
#print PolymerGas.Thermal.LabelMatch.upper
#print axioms PolymerGas.Thermal.LabelMatch.upper

#check PolymerGas.Thermal.LabelMatch.size
#print PolymerGas.Thermal.LabelMatch.size
#print axioms PolymerGas.Thermal.LabelMatch.size

#check PolymerGas.Thermal.match_electric
#print PolymerGas.Thermal.match_electric
#print axioms PolymerGas.Thermal.match_electric

#check PolymerGas.Thermal.match_magnetic
#print PolymerGas.Thermal.match_magnetic
#print axioms PolymerGas.Thermal.match_magnetic

#check PolymerGas.Thermal.ChainMatch.roots_card
#print PolymerGas.Thermal.ChainMatch.roots_card
#print axioms PolymerGas.Thermal.ChainMatch.roots_card

#check PolymerGas.Thermal.site_block
#print PolymerGas.Thermal.site_block
#print axioms PolymerGas.Thermal.site_block

#check PolymerGas.Thermal.site_space
#print PolymerGas.Thermal.site_space
#print axioms PolymerGas.Thermal.site_space

#check PolymerGas.Thermal.address_map
#print PolymerGas.Thermal.address_map
#print axioms PolymerGas.Thermal.address_map

#check PolymerGas.Thermal.site_inj
#print PolymerGas.Thermal.site_inj
#print axioms PolymerGas.Thermal.site_inj

#check PolymerGas.Thermal.site_covers
#print PolymerGas.Thermal.site_covers
#print axioms PolymerGas.Thermal.site_covers

#check PolymerGas.Thermal.site_meet
#print PolymerGas.Thermal.site_meet
#print axioms PolymerGas.Thermal.site_meet

#check PolymerGas.Thermal.slab_span
#print PolymerGas.Thermal.slab_span
#print axioms PolymerGas.Thermal.slab_span

#check PolymerGas.Thermal.boundary_band
#print PolymerGas.Thermal.boundary_band
#print axioms PolymerGas.Thermal.boundary_band

#check PolymerGas.Thermal.small_lift
#print PolymerGas.Thermal.small_lift
#print axioms PolymerGas.Thermal.small_lift

#check PolymerGas.Thermal.small_project
#print PolymerGas.Thermal.small_project
#print axioms PolymerGas.Thermal.small_project

#check PolymerGas.Thermal.size_match
#print PolymerGas.Thermal.size_match
#print axioms PolymerGas.Thermal.size_match

#check PolymerGas.Thermal.time_address
#print PolymerGas.Thermal.time_address
#print axioms PolymerGas.Thermal.time_address

#check PolymerGas.Thermal.block_map
#print PolymerGas.Thermal.block_map
#print axioms PolymerGas.Thermal.block_map

#check PolymerGas.Thermal.InBand.widen
#print PolymerGas.Thermal.InBand.widen
#print axioms PolymerGas.Thermal.InBand.widen

#check PolymerGas.Thermal.anchor_mem
#print PolymerGas.Thermal.anchor_mem
#print axioms PolymerGas.Thermal.anchor_mem

#check PolymerGas.Thermal.anchor_lift
#print PolymerGas.Thermal.anchor_lift
#print axioms PolymerGas.Thermal.anchor_lift

#check PolymerGas.Thermal.lifted_center
#print PolymerGas.Thermal.lifted_center
#print axioms PolymerGas.Thermal.lifted_center

#check PolymerGas.Thermal.tuple_equiv
#print PolymerGas.Thermal.tuple_equiv
#print axioms PolymerGas.Thermal.tuple_equiv

#check PolymerGas.Thermal.admissible_iff
#print PolymerGas.Thermal.admissible_iff
#print axioms PolymerGas.Thermal.admissible_iff

#check PolymerGas.Thermal.tuple_lift_exists
#print PolymerGas.Thermal.tuple_lift_exists
#print axioms PolymerGas.Thermal.tuple_lift_exists

#check PolymerGas.Thermal.tuple_project_exists
#print PolymerGas.Thermal.tuple_project_exists
#print axioms PolymerGas.Thermal.tuple_project_exists

#check PolymerGas.Thermal.comparison_purity
#print PolymerGas.Thermal.comparison_purity
#print axioms PolymerGas.Thermal.comparison_purity

#check PolymerGas.Thermal.uniform_component_tail
#print PolymerGas.Thermal.uniform_component_tail
#print axioms PolymerGas.Thermal.uniform_component_tail

#check PolymerGas.Thermal.aligned_map
#print PolymerGas.Thermal.aligned_map
#print axioms PolymerGas.Thermal.aligned_map

#check PolymerGas.Thermal.unpair_support
#print PolymerGas.Thermal.unpair_support
#print axioms PolymerGas.Thermal.unpair_support

#check PolymerGas.Thermal.unpair_value
#print PolymerGas.Thermal.unpair_value
#print axioms PolymerGas.Thermal.unpair_value

#check PolymerGas.Thermal.unpair_match
#print PolymerGas.Thermal.unpair_match
#print axioms PolymerGas.Thermal.unpair_match

#check PolymerGas.Thermal.Winds
#print PolymerGas.Thermal.Winds
#check PolymerGas.Thermal.electricWinding
#print PolymerGas.Thermal.electricWinding
#check PolymerGas.Thermal.magneticWinding
#print PolymerGas.Thermal.magneticWinding
#check PolymerGas.Thermal.WindingUpper
#print PolymerGas.Thermal.WindingUpper

#check PolymerGas.Thermal.probability_mono
#print PolymerGas.Thermal.probability_mono
#print axioms PolymerGas.Thermal.probability_mono

#check PolymerGas.Thermal.occupied_mass
#print PolymerGas.Thermal.occupied_mass
#print axioms PolymerGas.Thermal.occupied_mass

#check PolymerGas.Thermal.nonbounding_mass
#print PolymerGas.Thermal.nonbounding_mass
#print axioms PolymerGas.Thermal.nonbounding_mass

#check PolymerGas.Thermal.electric_size
#print PolymerGas.Thermal.electric_size
#print axioms PolymerGas.Thermal.electric_size

#check PolymerGas.Thermal.magnetic_size
#print PolymerGas.Thermal.magnetic_size
#print axioms PolymerGas.Thermal.magnetic_size

#check PolymerGas.Thermal.winding_subset
#print PolymerGas.Thermal.winding_subset
#print axioms PolymerGas.Thermal.winding_subset

#check PolymerGas.Thermal.absorb_polynomial
#print PolymerGas.Thermal.absorb_polynomial
#print axioms PolymerGas.Thermal.absorb_polynomial

#check PolymerGas.Thermal.winding_of_tail
#print PolymerGas.Thermal.winding_of_tail
#print axioms PolymerGas.Thermal.winding_of_tail

#check PolymerGas.Thermal.winding_upper
#print PolymerGas.Thermal.winding_upper
#print axioms PolymerGas.Thermal.winding_upper

open Cubical Activity Gas Spacetime Quantum Pressure Filter Matrix

section
-- Radius one need not survive taking the difference at the previous slot.
example : let z := fun i : ZMod 8 => if i = 1 then (1 : ℤ) else 0
    z (2-1) - z 2 = 1 := by decide

example : ¬ Span 1 (0 : ZMod 8) 2 := by
  rintro ⟨j,hj,hj',he⟩
  have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  rcases this with rfl|rfl|rfl <;> exact absurd he (by decide)

-- Incoming slab on the two sides of the cut.
example : ∀ i : Fin 16, ((i.val+1)%16)/2 = 0 ↔ i.val = 0 ∨ i.val = 15 := by decide
example : ∀ i : Fin 32, ((i.val+1)%32)/2 = 0 ↔ i.val = 0 ∨ i.val = 31 := by decide
example : ∀ i : Fin 32, ((i.val+1)%32)/2 = 8 ↔ i.val = 15 ∨ i.val = 16 := by decide
example : (31:ℕ)%16 = 15 ∧ (16:ℕ)%16 = 0 := by decide

example : slabIndex true (-1 : ZMod 32) = 0 := by decide
example : slabIndex false (-1 : ZMod 32) = 31 := by decide
example : Thermal.sheet 32 false (-1 : ZMod 16) = 15 ∧
    Thermal.sheet 32 true (-1 : ZMod 16) = 31 := by decide

example : tupleRadius 7 = 0 ∧ tupleRadius 8 = 12 ∧ tupleRadius 15 = 12 := by decide
example (L : ℕ) (hl : 0 < L) : 2*(tupleRadius L+L+1) < 8*L :=
  radius_fits hl le_rfl

example (L : ℕ) (hl : 0 < L) : tupleRadius L + (tupleRadius L + tupleRadius L) < 8*L := by
  unfold tupleRadius
  omega

variable {b B a : ℕ} [NeZero b] [NeZero B] [NeZero a] (C : TimeCover b B a)

example (i : ZMod (b*a)) (s : Bool) :
    ∃! j, C.fine j = i ∧ (equalBlocks B a).owner (slabIndex true j) =
      Thermal.sheet B s ((equalBlocks b a).owner (slabIndex true i)) :=
  fine_owner C.twice C.coarse C.fine true i _ (sheet_projects C.coarse _ _)

example (d : Bool) (i : ZMod (b*a)) :
    Span 1 ((equalBlocks b a).owner i) ((equalBlocks b a).owner (slabIndex d (i-1))) :=
  (slab_span (equalBlocks b a) d i).2

example (j : ZMod (B*a)) :
    C.coarse ((equalBlocks B a).owner (slabIndex true j)) =
      (equalBlocks b a).owner (C.fine j + 1) :=
  project_aligned_owner C.twice C.coarse C.fine true j

example {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) (d : Bool) (c : ZMod B) :
    ChainMatch C d 0 c (0 : Spacetime.Col X p (B*a)) 0 :=
  ⟨by simp [InBand],by simp,by simp⟩

example {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) (d : Bool) (c : ZMod B)
    (w : Spacetime.Col X p (b*a)) (hw : InBand (equalBlocks b a) d 0 (C.coarse c) w) :
    ∃! z, ChainMatch C d 0 c z w := by
  have hb := NeZero.pos b
  obtain ⟨z,hz⟩ := ChainMatch.lift_exists C (by omega) hw
  exact ⟨z,hz,fun _ hy => hy.up_unique hz (by omega)⟩

example {R : Type} [CommRing R] (X : Cellular R) (p : ℤ)
    (i : ZMod (B*a)) (x : X.cell p) :
    C.cellMap (X := X) (p := p) (.inr (i,x)) = .inr (C.fine i,x) := rfl

example {R : Type} [CommRing R] (X : Cellular R) (p : ℤ) (c : ZMod B)
    (z : Spacetime.Col X (p+1) (B*a)) (hz : InBand (equalBlocks B a) true 0 c z) :
    InBand (equalBlocks B a) true 1 c ((product X (B*a)).boundary p z) :=
  boundary_band _ _ hz

example {R : Type} [CommRing R] (X : Cellular R) (p : ℤ)
    {z : Spacetime.Col X (p+1) (B*a)} {w : Spacetime.Col X (p+1) (b*a)}
    (c : ZMod B) (hz : ChainMatch C false 1 c z w) (hb : 5 ≤ b) :
    (product X (B*a)).boundary p z = 0 ↔ (product X (b*a)).boundary p w = 0 :=
  hz.closed (by omega)

example {D L : ℕ} {p : ℤ} (i : Site D L p B) :
    horizontal (C.siteMap i) ↔ horizontal i := by cases i <;> exact Iff.rfl

example {D L : ℕ} {p : ℤ} (i : Site D L p B) (hb : 2 ≤ b) :
    Covers (C.siteMap i) (C.siteMap i) ↔ Covers i i :=
  site_covers C (r := 0) (by omega) (Span.refl _ _) (Span.refl _ _)

example {I : Type} (G : Contact I) : G.Connected (0 : I → ℕ) ↔ G.Connected (0 : I → ℕ) :=
  connected_transport id (by simp) (by simp) (by simp) (by simp)
end

section
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)
    (u : HermitianData (torus (ZMod N) D L) (k+1)) (t : ℝ)

example : CircleLifts h u t 1 := circle_lifts h u t 1
example : CircleLifts h u 0 3 := circle_lifts h u 0 3
example : LiftsInRange h u 1 := lifts_in_range h u 1

example (a : ℕ) [NeZero a] :
    circleLog h u t (16*L) a = circleLog h u t (8*L) a + circleLog h u t (8*L) a :=
  double_log h u t a (circle_lifts h u t a)

example (v : HermitianData (torus (ZMod 4) 4 L) 1) :
    CircleLifts (k := 0) (q := 0) (by decide) v t 2 :=
  circle_lifts _ v t 2

example (v : HermitianData (torus (ZMod 3) 5 L) 2) :
    CircleLifts (k := 1) (q := 0) (by decide) v t 1 :=
  circle_lifts _ v t 1

example (w : CircleTuple h N L (8*L) 1 0) :
    tupleAnchor h w ∈ footprint (w.val 0) := anchor_mem h w

example (w : CircleTuple h N L (8*L) 1 1) (hw : w.val 0 = w.val 1) :
    ∃ z : CircleTuple h N L (16*L) 1 1, z.val 0 = z.val 1 := by
  let C := TimeCover.ofDouble (b := 8*L) (B := 16*L) (a := 1) (by omega)
  obtain ⟨z,hz⟩ := anchor_lift h C le_rfl w true
  have he := hz 0
  rw [hw] at he
  have hr := radius_fits (NeZero.pos L) (b := 8*L) le_rfl
  exact ⟨z,he.upper (hz 1) (Span.refl _ 0) (by omega)⟩

example (n : ℕ) :
    Nonempty (Bool × CircleTuple h N L (8*L) 2 n ≃ CircleTuple h N L (16*L) 2 n) := by
  let C := TimeCover.ofDouble (b := 8*L) (B := 16*L) (a := 2) (by omega)
  obtain ⟨e,_⟩ := tuple_equiv (N := N) (n := n) h C le_rfl
  exact ⟨e⟩
end

section
variable {N D L k q : ℕ} [NeZero N] [NeZero L]
    (h : (k : ℤ)+1+1+(q+1)+1 = D)

example (X : Cellular (ZMod N)) (p : ℤ) (G : Contact (X.cell (p+1))) :
    ¬ Winds X p G 0 := by simp [Winds]

example (x : Bool → ZMod 4) : (sites x).card = mass x := occupied_mass x

example : (sites (fun i : Bool => if i then (2 : ZMod 4) else 0)).card = 1 := by
  rw [occupied_mass]
  simp [Cubical.mass,show (2 : ZMod 4) ≠ 0 by decide]

example : electricWinding (N := N) (L := L) k ⊆ componentEvent h (L^(k+1)) :=
  (winding_subset h).1

example : magneticWinding (N := N) (L := L) h ⊆ componentEvent h (L^(q+1)) :=
  (winding_subset h).2

example {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ L : ℕ in atTop,
      C * (L:ℝ)^5 * Real.exp (-c*L) ≤ Real.exp (-(c/2)*L) := by
  filter_upwards [absorb_polynomial 5 hC hc] with L hL
  exact hL L le_rfl

example (ρ : Op 4 ((torus (ZMod 4) 5 L).cell (((2:ℕ):ℤ)+1))) (c : ℝ)
    (hw : WindingUpper (k := 1) (q := 0) (D := 5) (L := L) (N := 4) (by decide) c ρ) :
    probability (torus (ZMod 4) 5 L) 2 (electricWinding 1) ρ ≤ Real.exp (-c*(L:ℝ)^2) :=
  hw.1
end
end
