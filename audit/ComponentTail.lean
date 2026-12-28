import PolymerGas

open PolymerGas PolymerGas.Thermal
open scoped Classical
noncomputable section

#check PolymerGas.Thermal.HasComponent
#print PolymerGas.Thermal.HasComponent
#check PolymerGas.Thermal.LayerBound
#print PolymerGas.Thermal.LayerBound
#check PolymerGas.Thermal.Seen
#print PolymerGas.Thermal.Seen
#check PolymerGas.Thermal.Visible
#print PolymerGas.Thermal.Visible
#check PolymerGas.Thermal.Witness
#print PolymerGas.Thermal.Witness
#check PolymerGas.Thermal.avoid
#print PolymerGas.Thermal.avoid
#check PolymerGas.Thermal.componentEvent
#print PolymerGas.Thermal.componentEvent
#check PolymerGas.Thermal.componentRatio
#print PolymerGas.Thermal.componentRatio
#check PolymerGas.Thermal.cutCell
#print PolymerGas.Thermal.cutCell
#check PolymerGas.Thermal.cutTest
#print PolymerGas.Thermal.cutTest
#check PolymerGas.Thermal.decayFactor
#print PolymerGas.Thermal.decayFactor
#check PolymerGas.Thermal.decayRate
#print PolymerGas.Thermal.decayRate
#check PolymerGas.Thermal.dualRead
#print PolymerGas.Thermal.dualRead
#check PolymerGas.Thermal.eventGas
#print PolymerGas.Thermal.eventGas
#check PolymerGas.Thermal.fineSteps
#print PolymerGas.Thermal.fineSteps
#check PolymerGas.Thermal.isMarked
#print PolymerGas.Thermal.isMarked
#check PolymerGas.Thermal.keep
#print PolymerGas.Thermal.keep
#check PolymerGas.Thermal.onCut
#print PolymerGas.Thermal.onCut
#check PolymerGas.Thermal.refinedE
#print PolymerGas.Thermal.refinedE
#check PolymerGas.Thermal.refinedM
#print PolymerGas.Thermal.refinedM
#check PolymerGas.Thermal.smallMask
#print PolymerGas.Thermal.smallMask
#check PolymerGas.Thermal.steps
#print PolymerGas.Thermal.steps
#check PolymerGas.Thermal.testedTerm
#print PolymerGas.Thermal.testedTerm
#check PolymerGas.Thermal.visibleRoster
#print PolymerGas.Thermal.visibleRoster

#check PolymerGas.Thermal.all_families
#print PolymerGas.Thermal.all_families
#print axioms PolymerGas.Thermal.all_families

#check PolymerGas.Thermal.avoid_product
#print PolymerGas.Thermal.avoid_product
#print axioms PolymerGas.Thermal.avoid_product

#check PolymerGas.Thermal.combined_cost
#print PolymerGas.Thermal.combined_cost
#print axioms PolymerGas.Thermal.combined_cost

#check PolymerGas.Thermal.component_assemble
#print PolymerGas.Thermal.component_assemble
#print axioms PolymerGas.Thermal.component_assemble

#check PolymerGas.Thermal.component_congr
#print PolymerGas.Thermal.component_congr
#print axioms PolymerGas.Thermal.component_congr

#check PolymerGas.Thermal.component_gas
#print PolymerGas.Thermal.component_gas
#print axioms PolymerGas.Thermal.component_gas

#check PolymerGas.Thermal.component_limit
#print PolymerGas.Thermal.component_limit
#print axioms PolymerGas.Thermal.component_limit

#check PolymerGas.Thermal.component_probability
#print PolymerGas.Thermal.component_probability
#print axioms PolymerGas.Thermal.component_probability

#check PolymerGas.Thermal.component_ratio_eq
#print PolymerGas.Thermal.component_ratio_eq
#print axioms PolymerGas.Thermal.component_ratio_eq

#check PolymerGas.Thermal.component_size
#print PolymerGas.Thermal.component_size
#print axioms PolymerGas.Thermal.component_size

#check PolymerGas.Thermal.component_term
#print PolymerGas.Thermal.component_term
#print axioms PolymerGas.Thermal.component_term

#check PolymerGas.Thermal.cut_event
#print PolymerGas.Thermal.cut_event
#print axioms PolymerGas.Thermal.cut_event

#check PolymerGas.Thermal.cut_meet
#print PolymerGas.Thermal.cut_meet
#print axioms PolymerGas.Thermal.cut_meet

#check PolymerGas.Thermal.cut_size
#print PolymerGas.Thermal.cut_size
#print axioms PolymerGas.Thermal.cut_size

#check PolymerGas.Thermal.decay_positive
#print PolymerGas.Thermal.decay_positive
#print axioms PolymerGas.Thermal.decay_positive

#check PolymerGas.Thermal.deletion_cost
#print PolymerGas.Thermal.deletion_cost
#print axioms PolymerGas.Thermal.deletion_cost

#check PolymerGas.Thermal.difference_term
#print PolymerGas.Thermal.difference_term
#print axioms PolymerGas.Thermal.difference_term

#check PolymerGas.Thermal.dual_cut
#print PolymerGas.Thermal.dual_cut
#print axioms PolymerGas.Thermal.dual_cut

#check PolymerGas.Thermal.electric_transport
#print PolymerGas.Thermal.electric_transport
#print axioms PolymerGas.Thermal.electric_transport

#check PolymerGas.Thermal.extended_layers
#print PolymerGas.Thermal.extended_layers
#print axioms PolymerGas.Thermal.extended_layers

#check PolymerGas.Thermal.fine_layers
#print PolymerGas.Thermal.fine_layers
#print axioms PolymerGas.Thermal.fine_layers

#check PolymerGas.Thermal.fine_steps_eq
#print PolymerGas.Thermal.fine_steps_eq
#print axioms PolymerGas.Thermal.fine_steps_eq

#check PolymerGas.Thermal.finite_tail
#print PolymerGas.Thermal.finite_tail
#print axioms PolymerGas.Thermal.finite_tail

#check PolymerGas.Thermal.fixed_cost
#print PolymerGas.Thermal.fixed_cost
#print axioms PolymerGas.Thermal.fixed_cost

#check PolymerGas.Thermal.fixed_difference
#print PolymerGas.Thermal.fixed_difference
#print axioms PolymerGas.Thermal.fixed_difference

#check PolymerGas.Thermal.full_tail
#print PolymerGas.Thermal.full_tail
#print axioms PolymerGas.Thermal.full_tail

#check PolymerGas.Thermal.gibbs_tail
#print PolymerGas.Thermal.gibbs_tail
#print axioms PolymerGas.Thermal.gibbs_tail

#check PolymerGas.Thermal.grid_electric
#print PolymerGas.Thermal.grid_electric
#print axioms PolymerGas.Thermal.grid_electric

#check PolymerGas.Thermal.grid_magnetic
#print PolymerGas.Thermal.grid_magnetic
#print axioms PolymerGas.Thermal.grid_magnetic

#check PolymerGas.Thermal.grid_rosters
#print PolymerGas.Thermal.grid_rosters
#print axioms PolymerGas.Thermal.grid_rosters

#check PolymerGas.Thermal.index_lt
#print PolymerGas.Thermal.index_lt
#print axioms PolymerGas.Thermal.index_lt

#check PolymerGas.Thermal.keep_change
#print PolymerGas.Thermal.keep_change
#print axioms PolymerGas.Thermal.keep_change

#check PolymerGas.Thermal.keep_norm
#print PolymerGas.Thermal.keep_norm
#print axioms PolymerGas.Thermal.keep_norm

#check PolymerGas.Thermal.large_cost
#print PolymerGas.Thermal.large_cost
#print axioms PolymerGas.Thermal.large_cost

#check PolymerGas.Thermal.layer_tail
#print PolymerGas.Thermal.layer_tail
#print axioms PolymerGas.Thermal.layer_tail

#check PolymerGas.Thermal.marked_cost
#print PolymerGas.Thermal.marked_cost
#print axioms PolymerGas.Thermal.marked_cost

#check PolymerGas.Thermal.marked_families
#print PolymerGas.Thermal.marked_families
#print axioms PolymerGas.Thermal.marked_families

#check PolymerGas.Thermal.mask_amplitude
#print PolymerGas.Thermal.mask_amplitude
#print axioms PolymerGas.Thermal.mask_amplitude

#check PolymerGas.Thermal.mask_norm
#print PolymerGas.Thermal.mask_norm
#print axioms PolymerGas.Thermal.mask_norm

#check PolymerGas.Thermal.mask_weights
#print PolymerGas.Thermal.mask_weights
#print axioms PolymerGas.Thermal.mask_weights

#check PolymerGas.Thermal.piece_on_cut
#print PolymerGas.Thermal.piece_on_cut
#print axioms PolymerGas.Thermal.piece_on_cut

#check PolymerGas.Thermal.projected_difference
#print PolymerGas.Thermal.projected_difference
#print axioms PolymerGas.Thermal.projected_difference

#check PolymerGas.Thermal.projected_tail
#print PolymerGas.Thermal.projected_tail
#print axioms PolymerGas.Thermal.projected_tail

#check PolymerGas.Thermal.ratio_estimate
#print PolymerGas.Thermal.ratio_estimate
#print axioms PolymerGas.Thermal.ratio_estimate

#check PolymerGas.Thermal.refined_control
#print PolymerGas.Thermal.refined_control
#print axioms PolymerGas.Thermal.refined_control

#check PolymerGas.Thermal.refined_layers
#print PolymerGas.Thermal.refined_layers
#print axioms PolymerGas.Thermal.refined_layers

#check PolymerGas.Thermal.refined_weights
#print PolymerGas.Thermal.refined_weights
#print axioms PolymerGas.Thermal.refined_weights

#check PolymerGas.Thermal.relative_lower
#print PolymerGas.Thermal.relative_lower
#print axioms PolymerGas.Thermal.relative_lower

#check PolymerGas.Thermal.restricted_gas
#print PolymerGas.Thermal.restricted_gas
#print axioms PolymerGas.Thermal.restricted_gas

#check PolymerGas.Thermal.restricted_test
#print PolymerGas.Thermal.restricted_test
#print axioms PolymerGas.Thermal.restricted_test

#check PolymerGas.Thermal.seen_size
#print PolymerGas.Thermal.seen_size
#print axioms PolymerGas.Thermal.seen_size

#check PolymerGas.Thermal.short_cutoff
#print PolymerGas.Thermal.short_cutoff
#print axioms PolymerGas.Thermal.short_cutoff

#check PolymerGas.Thermal.short_decay
#print PolymerGas.Thermal.short_decay
#print axioms PolymerGas.Thermal.short_decay

#check PolymerGas.Thermal.short_tail
#print PolymerGas.Thermal.short_tail
#print axioms PolymerGas.Thermal.short_tail

#check PolymerGas.Thermal.short_volume
#print PolymerGas.Thermal.short_volume
#print axioms PolymerGas.Thermal.short_volume

#check PolymerGas.Thermal.small_cost
#print PolymerGas.Thermal.small_cost
#print axioms PolymerGas.Thermal.small_cost

#check PolymerGas.Thermal.tested_electric
#print PolymerGas.Thermal.tested_electric
#print axioms PolymerGas.Thermal.tested_electric

#check PolymerGas.Thermal.tested_factor
#print PolymerGas.Thermal.tested_factor
#print axioms PolymerGas.Thermal.tested_factor

#check PolymerGas.Thermal.tested_magnetic
#print PolymerGas.Thermal.tested_magnetic
#print axioms PolymerGas.Thermal.tested_magnetic

#check PolymerGas.Thermal.tested_rosters
#print PolymerGas.Thermal.tested_rosters
#print axioms PolymerGas.Thermal.tested_rosters

#check PolymerGas.Thermal.total_sub
#print PolymerGas.Thermal.total_sub
#print axioms PolymerGas.Thermal.total_sub

#check PolymerGas.Thermal.unrestricted_gas
#print PolymerGas.Thermal.unrestricted_gas
#print axioms PolymerGas.Thermal.unrestricted_gas

#check PolymerGas.Thermal.vertical_count
#print PolymerGas.Thermal.vertical_count
#print axioms PolymerGas.Thermal.vertical_count

#check PolymerGas.Thermal.witness_determined
#print PolymerGas.Thermal.witness_determined
#print axioms PolymerGas.Thermal.witness_determined

#check PolymerGas.Thermal.witness_index
#print PolymerGas.Thermal.witness_index
#print axioms PolymerGas.Thermal.witness_index

#check PolymerGas.Thermal.witness_roster
#print PolymerGas.Thermal.witness_roster
#print axioms PolymerGas.Thermal.witness_roster

#check PolymerGas.Thermal.witness_size
#print PolymerGas.Thermal.witness_size
#print axioms PolymerGas.Thermal.witness_size

open Cubical Activity Gas Pressure Cluster Filter Topology

section
variable {I : Type} [Fintype I] (G : Contact I) (r : ℕ)

-- Even at r = 0 there must be an occupied root.
example : ¬ HasComponent G r (0 : I → ZMod 4) := by simp [HasComponent]

example (x : I → ZMod 4) :
    HasComponent G r x ↔ HasComponent G r (-x) :=
  component_congr G r (by simp)

example (x : I → ZMod 4) (h : Fintype.card I < r) : ¬ HasComponent G r x :=
  fun hw => h.not_ge ((component_size G r hw).trans (Finset.card_le_univ _))

example (x : I → ZMod 3) (i : I) (hi : x i ≠ 0) : HasComponent G 1 x := by
  refine ⟨i,hi,Finset.card_pos.mpr ⟨i,?_⟩⟩
  rwa [mem_sites,Contact.piece_self]

-- Disconnected measured support need not have a component as big as its cardinality.
example :
    let H : Contact Bool := ⟨Eq,fun _ => rfl,fun _ _ h => h.symm⟩
    let x := fun _ : Bool => (1 : ZMod 3)
    (sites x).card = 2 ∧ ¬ HasComponent H 2 x := by
  intro H x
  have hr (i j) (h : H.Reach x i j) : i = j := by
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans e.2.2
  constructor
  · simp [sites,x]
  · rintro ⟨i,_,hi⟩
    have hs : sites (H.piece x i) ⊆ {i} := fun j hj => Finset.mem_singleton.mpr
      (hr i j (Contact.piece_ne.mp ((mem_sites j).mp hj)).1).symm
    have := hi.trans (Finset.card_le_card hs)
    simp at this
end

section
variable {N D L M m : ℕ} [NeZero M] [NeZero m] [NeZero L]
    {X : Cellular (ZMod N)} (G : Grid X D L) (T : TimeBlocks M m) (d : Bool)
    (x : Spacetime.Col X (0+1) M)

example (a : X.cell (0+1)) : onCut false x a = x (.inr (0,a)) := rfl
example (a : X.cell (0+1)) : onCut true x a = x (.inr (0-1,a)) := rfl
example (a : X.cell (0+1)) : onCut d x a = column d x a 0 := rfl

example (a : X.cell (0+1)) (y : Spacetime.Col X (0+1) 1) :
    onCut true y a = onCut false y a :=
  congrArg (fun i => y (.inr (i,a))) (Subsingleton.elim _ _)

example :
    let y := (0 : Site D L 1 m → ZMod 4)
    ((sites y).filter (fun i => ¬ horizontal i)).card ≤ 4 * retainedSize y :=
  vertical_count _ (by decide)

example (hg : Function.Injective (G.coord (0+1))) (h : Witness G d 9 x) :
    3 ≤ (roots G T d x).card := by
  have ht : 9 ≤ 4 * (roots G T d x).card := witness_size G T d 9 hg (by decide) x h
  omega

example : Visible G T d (4 * (roots G T d x).card) x := Or.inr le_rfl

example (s : Full G T d 0) (r : ℕ) (hg : Function.Injective (G.coord (0+1)))
    (he : visibleRoster G T d r s = ∅) : ¬ Witness G d r (Contact.assemble s).val := by
  rw [witness_roster G T d r hg (by decide),he]
  simp

example (z : Spacetime.Col X (0+1) M → ℂ) (h : Witness G d 1 x) : avoid G d 1 z x = 0 :=
  if_pos h

example (z : Spacetime.Col X (0+1) M → ℂ) (r : ℕ) :
    avoid G d r z 0 = z 0 := by
  apply if_neg
  simp [Witness,HasComponent,onCut]
end

section
example (y : ℝ) : y * Real.exp (Real.log (3/2)) / (2 - Real.exp (Real.log (3/2))) = 3*y := by
  rw [Real.exp_log (by norm_num)]
  ring

example (y : ℝ) : y * Real.exp 0 / (2 - Real.exp 0) = y := by norm_num

example {D : ℕ} {b : ℝ} (hb : 0 < b) (ht : b ≤ threshold D) :
    (∑' j : ℕ, (b * Real.exp 1 ^ 2) * ratio D b ^ j) ≤ 1 := by
  simpa using (layer_tail hb ht 0).2

example (a : Unit → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ t ∈ (∅ : Finset Unit).powerset, ∏ i ∈ t, a i) ≤ Real.exp (∑ i ∈ (∅ : Finset Unit), a i) :=
  all_families _ _ ha

example {I : Type} [Fintype I] (i₀ : I) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (P : I → Prop)
    (hp : ∀ i, P i ↔ i = i₀) :
    (∑ t ∈ Finset.univ.powerset, if ∃ i ∈ t, P i then ∏ i ∈ t, a i else 0) ≤
      a i₀ * Real.exp (∑ i, a i) := by
  have h := marked_families Finset.univ a P ha
  have he : Finset.univ.filter P = {i₀} := by ext i; simp [hp]
  rw [he,Finset.sum_singleton] at h
  exact h

example (z : Unit → ℂ) (a : Unit → ℝ) : Cluster.changeCost z a (fun _ => 1) = 0 := by
  simp [Cluster.changeCost]

example : (2 : ℝ) - Real.exp 0 ≤ ‖1 + (0 : ℂ)‖ := relative_lower (by simp)
end

section
variable (L : ℕ) [NeZero L] (r : ℕ)

example (u : HermitianData (torus (ZMod 4) 4 L) 1) (T : TimeBlocks 2 1) :
    0 ≤ (componentRatio (k := 0) (q := 0) (D := 4) (by decide) u 0 0 T r).re :=
  (component_probability (k := 0) (q := 0) (D := 4) (by decide) u 0 0 T r le_rfl).2.2.1

example (u : HermitianData (torus (ZMod 3) 5 L) 1) (T : TimeBlocks 3 2)
    (β : ℝ) (hb : 0 ≤ β) :
    (componentRatio (k := 0) (q := 1) (D := 5) (by decide) u β 1 T r).re ≤ 1 :=
  (component_probability (k := 0) (q := 1) (D := 5) (by decide) u β 1 T r hb).2.2.2

end

example : 2 * 2 * ((8-1 : ℕ)/(2*4)) < 8 :=
  index_lt (by decide) (by decide)

example : 2 * 4 * ((9-1 : ℕ)/(2*4)) < 9 :=
  index_lt (by decide) (by decide)

example (D L : ℕ) :
    volume D L (8*L) ≤ 2^D * 8 * (L:ℝ)^(D+1) := short_volume le_rfl

example (D : ℕ) :
    ∀ᶠ L : ℕ in atTop, 2 * largeCost D (8*L) L ≤ Real.log (3/2) := by
  filter_upwards [short_cutoff D] with L hL
  exact hL _ le_rfl

example {b : ℝ} (hb : 0 < b) (ht : b ≤ threshold 4) :
    0 < decayFactor 4 b ∧ 0 < decayRate 4 b := decay_positive (by decide) hb ht

example {b : ℝ} (hb : 0 < b) (ht : b ≤ threshold 4) (L : ℕ) :
    18 * volume 4 L (8*L) * ratio 4 b ^ ((1-1)/(2*4)) ≤
      decayFactor 4 b * (L:ℝ)^(4+1) * Real.exp (-decayRate 4 b * (1:ℕ)) :=
  short_decay (by decide) hb ht le_rfl 1

end
