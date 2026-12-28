import PolymerGas

open PolymerGas PolymerGas.Activity PolymerGas.Cubical
open scoped Classical
noncomputable section

#check PolymerGas.Activity.rawElectricZ
#check PolymerGas.Activity.rawMagneticZ
#check PolymerGas.Activity.rawTraceE
#check PolymerGas.Activity.rawTraceM
#check PolymerGas.Activity.contribution
#check PolymerGas.Activity.fullGas
#check PolymerGas.Activity.tests
#check PolymerGas.Activity.amplitude
#check PolymerGas.Activity.Control
#check PolymerGas.Activity.neutral
#check PolymerGas.Activity.physicalW
#check PolymerGas.Activity.physicalV
#check PolymerGas.Activity.smallWeights
#check PolymerGas.Activity.Full
#check PolymerGas.Activity.Little
#check PolymerGas.Activity.Apart
#check PolymerGas.Activity.large
#check PolymerGas.Activity.roster
#check PolymerGas.Activity.joined
#check PolymerGas.Activity.Clear
#check PolymerGas.Activity.valid
#check PolymerGas.Activity.Stable
#check PolymerGas.Activity.totalPhase

#check PolymerGas.Activity.rawElectricZ_eq
#print PolymerGas.Activity.rawElectricZ_eq
#print axioms PolymerGas.Activity.rawElectricZ_eq

#check PolymerGas.Activity.rawMagneticZ_eq
#print PolymerGas.Activity.rawMagneticZ_eq
#print axioms PolymerGas.Activity.rawMagneticZ_eq

#check PolymerGas.Activity.amplitude_empty
#print PolymerGas.Activity.amplitude_empty
#print axioms PolymerGas.Activity.amplitude_empty

#check PolymerGas.Activity.amplitude_le
#print PolymerGas.Activity.amplitude_le
#print axioms PolymerGas.Activity.amplitude_le

#check PolymerGas.Activity.normalized_rosters
#print PolymerGas.Activity.normalized_rosters
#print axioms PolymerGas.Activity.normalized_rosters

#check PolymerGas.Activity.fine_control
#print PolymerGas.Activity.fine_control
#print axioms PolymerGas.Activity.fine_control

#check PolymerGas.Activity.joined_iff
#print PolymerGas.Activity.joined_iff
#print axioms PolymerGas.Activity.joined_iff

#check PolymerGas.Activity.cross_product
#print PolymerGas.Activity.cross_product
#print axioms PolymerGas.Activity.cross_product

#check PolymerGas.Activity.joined_prod
#print PolymerGas.Activity.joined_prod
#print axioms PolymerGas.Activity.joined_prod

#check PolymerGas.Activity.joined_sum
#print PolymerGas.Activity.joined_sum
#print axioms PolymerGas.Activity.joined_sum

#check PolymerGas.Activity.extended_control
#print PolymerGas.Activity.extended_control
#print axioms PolymerGas.Activity.extended_control

#check PolymerGas.Activity.fixed_term
#print PolymerGas.Activity.fixed_term
#print axioms PolymerGas.Activity.fixed_term

#check PolymerGas.Activity.neutral_norm
#print PolymerGas.Activity.neutral_norm
#print axioms PolymerGas.Activity.neutral_norm

#check PolymerGas.Activity.neutral_exact
#print PolymerGas.Activity.neutral_exact
#print axioms PolymerGas.Activity.neutral_exact

#check PolymerGas.Activity.neutral_zero
#print PolymerGas.Activity.neutral_zero
#print axioms PolymerGas.Activity.neutral_zero

#check PolymerGas.Activity.neutral_support
#print PolymerGas.Activity.neutral_support
#print axioms PolymerGas.Activity.neutral_support

#check PolymerGas.Activity.neutral_shift
#print PolymerGas.Activity.neutral_shift
#print axioms PolymerGas.Activity.neutral_shift

#check PolymerGas.Activity.aligned_closed
#print PolymerGas.Activity.aligned_closed
#print axioms PolymerGas.Activity.aligned_closed

#check PolymerGas.Activity.unpair_total
#print PolymerGas.Activity.unpair_total
#print axioms PolymerGas.Activity.unpair_total

#check PolymerGas.Activity.magnetic_roster
#print PolymerGas.Activity.magnetic_roster
#print axioms PolymerGas.Activity.magnetic_roster

#check PolymerGas.Activity.phase_factors
#print PolymerGas.Activity.phase_factors
#print axioms PolymerGas.Activity.phase_factors

#check PolymerGas.Activity.split_character
#print PolymerGas.Activity.split_character
#print axioms PolymerGas.Activity.split_character

#check PolymerGas.Activity.physical_zero
#print PolymerGas.Activity.physical_zero
#print axioms PolymerGas.Activity.physical_zero

#check PolymerGas.Activity.physical_stable
#print PolymerGas.Activity.physical_stable
#print axioms PolymerGas.Activity.physical_stable

#check PolymerGas.Activity.trace_nonzero
#print PolymerGas.Activity.trace_nonzero
#print axioms PolymerGas.Activity.trace_nonzero

#check PolymerGas.Activity.eventually_trace_nonzero
#print PolymerGas.Activity.eventually_trace_nonzero
#print axioms PolymerGas.Activity.eventually_trace_nonzero

#check PolymerGas.Activity.raw_stable
#print PolymerGas.Activity.raw_stable
#print axioms PolymerGas.Activity.raw_stable

#check PolymerGas.Activity.full_projection
#print PolymerGas.Activity.full_projection
#print axioms PolymerGas.Activity.full_projection

#check PolymerGas.Activity.total_congr
#print PolymerGas.Activity.total_congr
#print axioms PolymerGas.Activity.total_congr

#check PolymerGas.Activity.double_congr
#print PolymerGas.Activity.double_congr
#print axioms PolymerGas.Activity.double_congr

#check PolymerGas.Activity.roster_injective
#print PolymerGas.Activity.roster_injective
#print axioms PolymerGas.Activity.roster_injective

#check PolymerGas.Activity.roster_good
#print PolymerGas.Activity.roster_good
#print axioms PolymerGas.Activity.roster_good

#check PolymerGas.Activity.roster_split
#print PolymerGas.Activity.roster_split
#print axioms PolymerGas.Activity.roster_split

#check PolymerGas.Activity.joined_full
#print PolymerGas.Activity.joined_full
#print axioms PolymerGas.Activity.joined_full

#check PolymerGas.Activity.large_iff
#print PolymerGas.Activity.large_iff
#print axioms PolymerGas.Activity.large_iff

#check PolymerGas.Activity.split_disjoint
#print PolymerGas.Activity.split_disjoint
#print axioms PolymerGas.Activity.split_disjoint

#check PolymerGas.Activity.joined_unique
#print PolymerGas.Activity.joined_unique
#print axioms PolymerGas.Activity.joined_unique

#check PolymerGas.Activity.split_gas
#print PolymerGas.Activity.split_gas
#print axioms PolymerGas.Activity.split_gas

#check PolymerGas.Activity.split_sum
#print PolymerGas.Activity.split_sum
#print axioms PolymerGas.Activity.split_sum

#check PolymerGas.Activity.controlled_gas
#print PolymerGas.Activity.controlled_gas
#print axioms PolymerGas.Activity.controlled_gas

#check PolymerGas.Activity.powerset_disjSum
#print PolymerGas.Activity.powerset_disjSum
#print axioms PolymerGas.Activity.powerset_disjSum

#check PolymerGas.Activity.primal_sum
#print PolymerGas.Activity.primal_sum
#print axioms PolymerGas.Activity.primal_sum

#check PolymerGas.Activity.dual_sum
#print PolymerGas.Activity.dual_sum
#print axioms PolymerGas.Activity.dual_sum

#check PolymerGas.Activity.trace_partition
#print PolymerGas.Activity.trace_partition
#print axioms PolymerGas.Activity.trace_partition

#check PolymerGas.Activity.partition_nonzero_of_normalized
#print PolymerGas.Activity.partition_nonzero_of_normalized
#print axioms PolymerGas.Activity.partition_nonzero_of_normalized

#check PolymerGas.Activity.transport_sum
#print PolymerGas.Activity.transport_sum
#print axioms PolymerGas.Activity.transport_sum

#check PolymerGas.Activity.roster_product
#print PolymerGas.Activity.roster_product
#print axioms PolymerGas.Activity.roster_product

#check PolymerGas.Activity.roster_sum
#print PolymerGas.Activity.roster_sum
#print axioms PolymerGas.Activity.roster_sum

example {α β : Type} (S : Finset α) (f : Finset (α ⊕ β) → ℂ) :
    (∑ u ∈ (S.disjSum (∅ : Finset β)).powerset, f u) =
      ∑ s ∈ S.powerset, f (s.disjSum (∅ : Finset β)) := by
  simpa using powerset_disjSum S (∅ : Finset β) f

example {N : ℕ} [NeZero N] {X Y I J : Type}
    [AddCommGroup X] [Module (ZMod N) X] [AddCommGroup Y] [Module (ZMod N) Y]
    (F : Y →ₗ[ZMod N] X →ₗ[ZMod N] ZMod N) (a : X) (b : Y)
    (x : I → X) (y : J → Y) :
    ZMod.stdAddChar (-(F (b + ∑ j ∈ (∅ : Finset J), y j)
      (a + ∑ i ∈ (∅ : Finset I), x i))) = ZMod.stdAddChar (-(F b a)) := by
  simp

/- An electric- or magnetic-class obstruction survives the addition of small boundaries. -/
example {X : Cellular (ZMod 4)} (Y : Dual X) (p : ℤ)
    (u : Y.Col (p+1+1)) (v : X.Col (p+1))
    (a : (Y.presentation p).B) (b : (X.presentation p).B)
    (hv : ∀ b : (X.presentation p).B, b.val.val ≠ v) :
    neutral Y p (u+a.val.val) (v+b.val.val) = 0 := by
  apply neutral_shift
  by_contra hn
  obtain ⟨c,hc⟩ := (neutral_support Y p u v hn).2
  exact hv c hc

example {X : Cellular (ZMod 4)} (Y : Dual X) (p : ℤ)
    (u : Y.Col (p+1+1)) (v : X.Col (p+1))
    (a : (Y.presentation p).B) (b : (X.presentation p).B)
    (hu : ∀ a : (Y.presentation p).B, a.val.val ≠ u) :
    neutral Y p (u+a.val.val) (v+b.val.val) = 0 := by
  apply neutral_shift
  by_contra hn
  obtain ⟨c,hc⟩ := (neutral_support Y p u v hn).1
  exact hu c hc

/- Opposite winding contributions may cancel even if each label winds. -/
example {X : Cellular (ZMod 4)} (Y : Dual X) (p : ℤ)
    (u : Y.Col (p+1+1)) (v : X.Col (p+1)) :
    neutral Y p (u + -u) (v + -v) = 1 := by
  rw [add_neg_cancel,add_neg_cancel,neutral_zero]

example (F : ZMod 4 →ₗ[ZMod 4] ZMod 4 →ₗ[ZMod 4] ZMod 4)
    (a b x y z : ZMod 4) :
    ZMod.stdAddChar (-(F (b + (y + z)) (a + x))) =
      ZMod.stdAddChar (-(F b a)) * ZMod.stdAddChar (-(F b x)) *
      (ZMod.stdAddChar (-(F y a)) * ZMod.stdAddChar (-(F z a))) *
      (ZMod.stdAddChar (-(F y x)) * ZMod.stdAddChar (-(F z x))) := by
  simpa [Finset.sum_pair,Finset.prod_pair] using split_character F a b
    (fun _ : Unit => x) (fun j : Bool => if j then z else y)
    {()} {false,true}

example {X : Cellular (ZMod 4)} (G : Grid X 4 9) (p : ℤ) (T : TimeBlocks 7 3) (S : Finset (Spacetime.Col X (p+1) 7))
    (s : Little G T false p)
    (hx : ¬ Clear S s) :
    (∏ i ∈ s.val, ∏ x ∈ S, exclude x i) = 0 := by
  rw [cross_product,if_neg hx]

example {X : Cellular (ZMod 4)} (G : Grid X 4 9) (p : ℤ) (T : TimeBlocks 7 3)
    (s : Little G T true p) :
    Gas.Good (Apart G T true p) (joined ∅ s) := by
  rw [joined_iff (G := G) (T := T) (d := true) (p := p) (Finset.empty_subset _) s]
  simp [Gas.Good,Clear]

example (T : TimeBlocks 1 1) :
    amplitude (p := 0) (q := 0) (D := 4) (L := 8) (N := 4) (by decide)
      (fun _ => 0) (fun _ => 0) T ∅ = 1 :=
  amplitude_empty _ _ _ _

example {X : Cellular (ZMod 4)} (G : Grid X 4 8) (T : TimeBlocks 7 3) (p : ℤ)
    (x : Spacetime.Col X (p+1) 7)
    (hx : (Spacetime.product X 7).boundary p x = 0)
    (hn : x ≠ 0)
    (hc : (G.fineContact T false (p+1)).Connected x)
    (hr : (roots G T false x).card = 1) :
    x ∈ large G T false p :=
  large_iff.mpr ⟨hx,hn,hc,by rw [hr]⟩

example {X : Cellular (ZMod 4)} (G : Grid X 4 8) (T : TimeBlocks 7 3) (p : ℤ) :
    (0 : Spacetime.Col X (p+1) 7) ∉ large G T true p :=
  fun hx => (large_iff.mp hx).2.1 rfl

example (τ : ℝ) (K : (torus (ZMod 4) 4 8).cell 3 → ℝ)
    (g : (torus (ZMod 4) 4 8).cell 2 → ZMod 4 → ℂ)
    (y : Spacetime.Col (dualGrid (ZMod 4) 4 8) 1 7) :
    rawTraceM (k := 0) (q := 0) (by decide) τ K g y =
      Gas.wtM (physicalW (k := 0) K g 7 τ) (unpair (D := 4) (p := 2) (q := 1) (by decide) y) := rfl

/- Composite modulus, threshold equality and one block with a single time slice. -/
set_option maxHeartbeats 600000 in
example {L : ℕ} [NeZero L] (hL : errorBound 4 1 L ≤ 1 / 2) :
    Matrix.trace ((Quantum.transfer (torus (ZMod 4) 4 L) 1
      (duration (threshold 4 / 4) 1 : ℝ) (fun _ => 1) (fun _ => 1)
      (fun _ _ => 0) (fun _ _ => 0)) ^ 1) ≠ 0 := by
  have hp : 0 < threshold 4 := by unfold threshold; positivity
  have hr : Extended 4 4 2 (threshold 4 / 4) 1 (duration (threshold 4 / 4) 1) 0 := by
    refine ⟨⟨by decide,by decide⟩,by norm_num,le_rfl,⟨by positivity,by push_cast; linarith⟩,
      le_rfl,?_⟩
    rw [mul_zero,Real.exp_zero,sub_self]
    unfold budget
    norm_num
    positivity
  have hm : 1 = ⌊duration (threshold 4 / 4) 1 / duration (threshold 4 / 4) 1⌋₊ := by
    rw [div_self hr.duration_pos.ne',Nat.floor_one]
  have ht := trace_nonzero (L := L) (k := 0) (fun _ => 1) (fun _ => 1)
    (fun _ _ => 0) (fun _ _ => 0) hr hm le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => rfl) (fun _ => rfl) (by simp) hL
  simpa only [Nat.cast_one,div_one,Complex.ofReal_one] using ht

end
