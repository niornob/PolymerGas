import PolymerGas

open PolymerGas PolymerGas.Gas Matrix
open scoped Classical

#print Gas.mass
#print Gas.Dominated
#print Gas.positive
#print Gas.polymerM
#print Gas.polymerE
#print Gas.fixedTerm
#print Gas.sectorTerm
#print Gas.SectorBound
#print Gas.peak
#print Gas.spatialPart
#print Gas.Contact.Rooted
#print Gas.Contact.Neighbor
#print Gas.Contact.DegreeLE
#print Gas.Contact.RootSets

#check Gas.absolute_double
#check Gas.norm_double
#check Gas.mass_nonneg
#check Gas.one_le_positive
#check Gas.positive_nonneg
#check Gas.dominated_le
#check Gas.phase_le
#check Gas.fixed_dominated
#check Gas.fixed_sum
#check Gas.background_le
#check Gas.sector_mass
#check Gas.sector_dominated
#check Gas.sector_sum
#check Gas.sector_le
#check Gas.all_sectors_le
#check Gas.finite_volume_majorant
#check Gas.peak_nonneg
#check Gas.le_peak
#check Gas.weight_le_peak
#check Gas.peak_empty
#check Gas.wtM_le_peak
#check Gas.wtE_le_peak
#check Gas.containing_le
#check Gas.marked_mass
#check Gas.marked_left
#check Gas.marked_right
#check Gas.partition_zero
#check Gas.spatialPart_electric
#check Gas.spatial_zero
#check Gas.zero_source
#check Gas.zero_source_denominators
#check Gas.normalized_zero_source
#check Gas.Contact.rooted_support
#check Gas.Contact.labelled_bound
#check Gas.parent_bound
#check Gas.Contact.rooted_support_count

#print Gas.absolute_double
#print Gas.norm_double
#print Gas.mass_nonneg
#print Gas.one_le_positive
#print Gas.positive_nonneg
#print Gas.dominated_le
#print Gas.phase_le
#print Gas.fixed_dominated
#print Gas.fixed_sum
#print Gas.background_le
#print Gas.sector_mass
#print Gas.sector_dominated
#print Gas.sector_sum
#print Gas.sector_le
#print Gas.all_sectors_le
#print Gas.finite_volume_majorant
#print Gas.peak_nonneg
#print Gas.le_peak
#print Gas.weight_le_peak
#print Gas.peak_empty
#print Gas.wtM_le_peak
#print Gas.wtE_le_peak
#print Gas.containing_le
#print Gas.marked_mass
#print Gas.marked_left
#print Gas.marked_right
#print Gas.partition_zero
#print Gas.spatialPart_electric
#print Gas.spatial_zero
#print Gas.zero_source
#print Gas.zero_source_denominators
#print Gas.normalized_zero_source
#print Gas.Contact.rooted_support
#print Gas.Contact.labelled_bound
#print Gas.parent_bound
#print Gas.Contact.rooted_support_count

#print axioms Gas.absolute_double
#print axioms Gas.norm_double
#print axioms Gas.mass_nonneg
#print axioms Gas.one_le_positive
#print axioms Gas.positive_nonneg
#print axioms Gas.dominated_le
#print axioms Gas.phase_le
#print axioms Gas.fixed_dominated
#print axioms Gas.fixed_sum
#print axioms Gas.background_le
#print axioms Gas.sector_mass
#print axioms Gas.sector_dominated
#print axioms Gas.sector_sum
#print axioms Gas.sector_le
#print axioms Gas.all_sectors_le
#print axioms Gas.finite_volume_majorant
#print axioms Gas.peak_nonneg
#print axioms Gas.le_peak
#print axioms Gas.weight_le_peak
#print axioms Gas.peak_empty
#print axioms Gas.wtM_le_peak
#print axioms Gas.wtE_le_peak
#print axioms Gas.containing_le
#print axioms Gas.marked_mass
#print axioms Gas.marked_left
#print axioms Gas.marked_right
#print axioms Gas.partition_zero
#print axioms Gas.spatialPart_electric
#print axioms Gas.spatial_zero
#print axioms Gas.zero_source
#print axioms Gas.zero_source_denominators
#print axioms Gas.normalized_zero_source
#print axioms Gas.Contact.rooted_support
#print axioms Gas.Contact.labelled_bound
#print axioms Gas.parent_bound
#print axioms Gas.Contact.rooted_support_count

#print Gas.Contact.growth
#print Gas.Contact.occupied
#check Gas.Contact.growth_nonneg
#check Gas.Contact.mem_occupied
#check Gas.Contact.rooted_polymer_count
#check Gas.Contact.rooted_polymer_weight
#print Gas.Contact.growth_nonneg
#print Gas.Contact.mem_occupied
#print Gas.Contact.rooted_polymer_count
#print Gas.Contact.rooted_polymer_weight
#print axioms Gas.Contact.growth_nonneg
#print axioms Gas.Contact.mem_occupied
#print axioms Gas.Contact.rooted_polymer_count
#print axioms Gas.Contact.rooted_polymer_weight

#check Gas.marked_union
#check Gas.majorant_rooted
#print Gas.marked_union
#print Gas.majorant_rooted
#print axioms Gas.marked_union
#print axioms Gas.majorant_rooted

namespace MajorantChecks
noncomputable section

private def u : Bool → ℂ := fun i => if i then -1 else 1
private def v : Bool → ℂ := fun j => if j then 2 * Complex.I else 1
private def c (i j : Bool) : ℂ := u i * (if j then -Complex.I else 1)

example : (∑ i, ∑ j, u i * v j) = 0 := by
  simp [u, v]
  ring

example : (∑ i, ∑ j, u i * v j * c i j) = 6 := by
  simp [u, v, c]
  ring_nf
  norm_num

example : (∑ i, ‖u i‖) * (∑ j, ‖v j‖) = 6 := by
  norm_num [u, v, Fintype.sum_bool, norm_mul]

example (w : Empty → ℂ) : (∑ i, ∑ j, u i * w j) = 0 ∧
    (∑ i, ‖u i‖) * (∑ j, ‖w j‖) = 0 := by simp

example (g : Empty → ZMod 4 → ℂ) : peak g = 0 := peak_empty g

private def isolated : Contact Bool := ⟨Eq, fun _ => rfl, fun _ _ h => h.symm⟩

private theorem deg : isolated.DegreeLE 0 := by
  intro i
  haveI : IsEmpty (isolated.Neighbor i) :=
    ⟨fun j => j.property.2 (Eq.symm j.property.1)⟩
  simp

example (n : ℕ) (hn : 2 ≤ n) : Fintype.card (isolated.RootSets false n) = 0 := by
  have h := Contact.rooted_support_count isolated false deg n (by omega)
  rw [Nat.cast_zero, mul_zero, zero_pow (by omega : n-1 ≠ 0)] at h
  exact Nat.cast_eq_zero.mp (le_antisymm h (Nat.cast_nonneg _))

example (w : Bool → ℂ) (h : w false = 0) :
    (∑ s : {s : Finset Bool // Good (fun _ _ => True) s},
      if false ∈ s.val then ∏ i ∈ s.val, ‖w i‖ else 0) ≤ 0 := by
  simpa only [h, norm_zero, zero_mul] using containing_le (fun _ _ => True) w false

private abbrev X := TimeCircle.circle (ZMod 4) 1
private def loop : X.Col (0+1) := fun _ => 1

private theorem cycle : X.boundary 0 loop = 0 := by
  change (TimeCircle.circle (ZMod 4) 1).bd 0 *ᵥ loop = 0
  rw [TimeCircle.single_edge, Matrix.zero_mulVec]

private theorem essential : loop ∉ LinearMap.range (X.boundary (0+1)) := by
  rintro ⟨z, hz⟩
  have h : z = 0 := by
    funext i
    have hi : (0 : ℤ)+1+1 = 0 ∨ (0 : ℤ)+1+1 = 1 := i.property
    omega
  rw [h, map_zero] at hz
  have bad : (0 : ZMod 4) = 1 := congrFun hz ⟨0, Or.inr rfl⟩
  exact (show (0 : ZMod 4) ≠ 1 by decide) bad

-- A genuine closed electric insertion on the one-edge circle, at every M.
example (M : ℕ) [NeZero M] (τ : ℂ) (J : X.cell 0 → ℂ) (K : X.cell (0+1+1) → ℂ) :
    X.boundary 0 loop = 0 ∧
    Gas.partition ((Spacetime.product X M).d 0) (Trace.W X 0 M τ K 0) (Trace.V X 0 M τ J 0)
      0 (Spacetime.electric X 0 M loop 0) = 0 ∧
    closedSum (Spacetime.productDual X M) 0 0 (Spacetime.electric X 0 M loop 0)
      (Trace.W X 0 M τ K 0) (Trace.V X 0 M τ J 0) = 0 := by
  have h : spatialPart X 0 M (Spacetime.electric X 0 M loop 0) ∉ LinearMap.range (X.boundary (0+1)) := by
    rw [spatialPart_electric]
    exact essential
  exact ⟨cycle, zero_source X M 0 τ J _ _ _ h, normalized_zero_source X M 0 τ J K _ h⟩

end
end MajorantChecks
