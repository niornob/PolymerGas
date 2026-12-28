import PolymerGas

open PolymerGas PolymerGas.Thermal
open scoped Classical
noncomputable section

#check PolymerGas.Thermal.AdjacentBands
#print PolymerGas.Thermal.AdjacentBands
#check PolymerGas.Thermal.CircleLifts
#print PolymerGas.Thermal.CircleLifts
#check PolymerGas.Thermal.LiftsInRange
#print PolymerGas.Thermal.LiftsInRange
#check PolymerGas.Thermal.ShortTuple
#print PolymerGas.Thermal.ShortTuple
#check PolymerGas.Thermal.TwoLifts
#print PolymerGas.Thermal.TwoLifts
#check PolymerGas.Thermal.circleCoeff
#print PolymerGas.Thermal.circleCoeff
#check PolymerGas.Thermal.circleGas
#print PolymerGas.Thermal.circleGas
#check PolymerGas.Thermal.circleLog
#print PolymerGas.Thermal.circleLog
#check PolymerGas.Thermal.circleWeights
#print PolymerGas.Thermal.circleWeights
#check PolymerGas.Thermal.coverCost
#print PolymerGas.Thermal.coverCost
#check PolymerGas.Thermal.coverError
#print PolymerGas.Thermal.coverError
#check PolymerGas.Thermal.degeneracy
#print PolymerGas.Thermal.degeneracy
#check PolymerGas.Thermal.equalBlocks
#print PolymerGas.Thermal.equalBlocks
#check PolymerGas.Thermal.equalKernel
#print PolymerGas.Thermal.equalKernel
#check PolymerGas.Thermal.equalWeights
#print PolymerGas.Thermal.equalWeights
#check PolymerGas.Thermal.fillingBand
#print PolymerGas.Thermal.fillingBand
#check PolymerGas.Thermal.interactions
#print PolymerGas.Thermal.interactions
#check PolymerGas.Thermal.labelBand
#print PolymerGas.Thermal.labelBand
#check PolymerGas.Thermal.labelSize
#print PolymerGas.Thermal.labelSize
#check PolymerGas.Thermal.lightCoeff
#print PolymerGas.Thermal.lightCoeff
#check PolymerGas.Thermal.lightLog
#print PolymerGas.Thermal.lightLog
#check PolymerGas.Thermal.localFactor
#print PolymerGas.Thermal.localFactor
#check PolymerGas.Thermal.longBound
#print PolymerGas.Thermal.longBound
#check PolymerGas.Thermal.plainCoeff
#print PolymerGas.Thermal.plainCoeff
#check PolymerGas.Thermal.plainE
#print PolymerGas.Thermal.plainE
#check PolymerGas.Thermal.plainM
#print PolymerGas.Thermal.plainM
#check PolymerGas.Thermal.plainSteps
#print PolymerGas.Thermal.plainSteps
#check PolymerGas.Thermal.powerTrace
#print PolymerGas.Thermal.powerTrace
#check PolymerGas.Thermal.purityRatio
#print PolymerGas.Thermal.purityRatio
#check PolymerGas.Thermal.realJ
#print PolymerGas.Thermal.realJ
#check PolymerGas.Thermal.realK
#print PolymerGas.Thermal.realK
#check PolymerGas.Thermal.sheet
#print PolymerGas.Thermal.sheet
#check PolymerGas.Thermal.shortBound
#print PolymerGas.Thermal.shortBound
#check PolymerGas.Thermal.spectralSum
#print PolymerGas.Thermal.spectralSum
#check PolymerGas.Thermal.stepMatrix
#print PolymerGas.Thermal.stepMatrix
#check PolymerGas.Thermal.stepState
#print PolymerGas.Thermal.stepState

#check PolymerGas.Thermal.AdjacentBands.flip
#print PolymerGas.Thermal.AdjacentBands.flip
#print axioms PolymerGas.Thermal.AdjacentBands.flip

#check PolymerGas.Thermal.band_contact
#print PolymerGas.Thermal.band_contact
#print axioms PolymerGas.Thermal.band_contact

#check PolymerGas.Thermal.band_nonempty
#print PolymerGas.Thermal.band_nonempty
#print axioms PolymerGas.Thermal.band_nonempty

#check PolymerGas.Thermal.band_phase
#print PolymerGas.Thermal.band_phase
#print axioms PolymerGas.Thermal.band_phase

#check PolymerGas.Thermal.band_short
#print PolymerGas.Thermal.band_short
#print axioms PolymerGas.Thermal.band_short

#check PolymerGas.Thermal.band_width
#print PolymerGas.Thermal.band_width
#print axioms PolymerGas.Thermal.band_width

#check PolymerGas.Thermal.circle_expansion
#print PolymerGas.Thermal.circle_expansion
#print axioms PolymerGas.Thermal.circle_expansion

#check PolymerGas.Thermal.circle_expansion_aux
#print PolymerGas.Thermal.circle_expansion_aux
#print axioms PolymerGas.Thermal.circle_expansion_aux

#check PolymerGas.Thermal.circle_light
#print PolymerGas.Thermal.circle_light
#print axioms PolymerGas.Thermal.circle_light

#check PolymerGas.Thermal.circle_stable
#print PolymerGas.Thermal.circle_stable
#print axioms PolymerGas.Thermal.circle_stable

#check PolymerGas.Thermal.circle_trace
#print PolymerGas.Thermal.circle_trace
#print axioms PolymerGas.Thermal.circle_trace

#check PolymerGas.Thermal.comparison_mesh
#print PolymerGas.Thermal.comparison_mesh
#print axioms PolymerGas.Thermal.comparison_mesh

#check PolymerGas.Thermal.compressed_tail
#print PolymerGas.Thermal.compressed_tail
#print axioms PolymerGas.Thermal.compressed_tail

#check PolymerGas.Thermal.correction_le
#print PolymerGas.Thermal.correction_le
#print axioms PolymerGas.Thermal.correction_le

#check PolymerGas.Thermal.cost_le
#print PolymerGas.Thermal.cost_le
#print axioms PolymerGas.Thermal.cost_le

#check PolymerGas.Thermal.cover_budget
#print PolymerGas.Thermal.cover_budget
#print axioms PolymerGas.Thermal.cover_budget

#check PolymerGas.Thermal.cover_small
#print PolymerGas.Thermal.cover_small
#print axioms PolymerGas.Thermal.cover_small

#check PolymerGas.Thermal.degeneracy_ge
#print PolymerGas.Thermal.degeneracy_ge
#print axioms PolymerGas.Thermal.degeneracy_ge

#check PolymerGas.Thermal.direct_tail
#print PolymerGas.Thermal.direct_tail
#print axioms PolymerGas.Thermal.direct_tail

#check PolymerGas.Thermal.disconnected_zero
#print PolymerGas.Thermal.disconnected_zero
#print axioms PolymerGas.Thermal.disconnected_zero

#check PolymerGas.Thermal.double_log
#print PolymerGas.Thermal.double_log
#print axioms PolymerGas.Thermal.double_log

#check PolymerGas.Thermal.double_purity
#print PolymerGas.Thermal.double_purity
#print axioms PolymerGas.Thermal.double_purity

#check PolymerGas.Thermal.equal_cut
#print PolymerGas.Thermal.equal_cut
#print axioms PolymerGas.Thermal.equal_cut

#check PolymerGas.Thermal.extended_resize
#print PolymerGas.Thermal.extended_resize
#print axioms PolymerGas.Thermal.extended_resize

#check PolymerGas.Thermal.kernel_bands
#print PolymerGas.Thermal.kernel_bands
#print axioms PolymerGas.Thermal.kernel_bands

#check PolymerGas.Thermal.label_cast
#print PolymerGas.Thermal.label_cast
#print axioms PolymerGas.Thermal.label_cast

#check PolymerGas.Thermal.label_pos
#print PolymerGas.Thermal.label_pos
#print axioms PolymerGas.Thermal.label_pos

#check PolymerGas.Thermal.label_span
#print PolymerGas.Thermal.label_span
#print axioms PolymerGas.Thermal.label_span

#check PolymerGas.Thermal.lift_band
#print PolymerGas.Thermal.lift_band
#print axioms PolymerGas.Thermal.lift_band

#check PolymerGas.Thermal.lift_count
#print PolymerGas.Thermal.lift_count
#print axioms PolymerGas.Thermal.lift_count

#check PolymerGas.Thermal.light_error
#print PolymerGas.Thermal.light_error
#print axioms PolymerGas.Thermal.light_error

#check PolymerGas.Thermal.light_remainder
#print PolymerGas.Thermal.light_remainder
#print axioms PolymerGas.Thermal.light_remainder

#check PolymerGas.Thermal.log_light
#print PolymerGas.Thermal.log_light
#print axioms PolymerGas.Thermal.log_light

#check PolymerGas.Thermal.long_comparison
#print PolymerGas.Thermal.long_comparison
#print axioms PolymerGas.Thermal.long_comparison

#check PolymerGas.Thermal.long_constants
#print PolymerGas.Thermal.long_constants
#print axioms PolymerGas.Thermal.long_constants

#check PolymerGas.Thermal.mesh_tail
#print PolymerGas.Thermal.mesh_tail
#print axioms PolymerGas.Thermal.mesh_tail

#check PolymerGas.Thermal.nearby_iff
#print PolymerGas.Thermal.nearby_iff
#print axioms PolymerGas.Thermal.nearby_iff

#check PolymerGas.Thermal.paired_coeff
#print PolymerGas.Thermal.paired_coeff
#print axioms PolymerGas.Thermal.paired_coeff

#check PolymerGas.Thermal.plain_factor
#print PolymerGas.Thermal.plain_factor
#print axioms PolymerGas.Thermal.plain_factor

#check PolymerGas.Thermal.plain_gas
#print PolymerGas.Thermal.plain_gas
#print axioms PolymerGas.Thermal.plain_gas

#check PolymerGas.Thermal.plain_ratio
#print PolymerGas.Thermal.plain_ratio
#print axioms PolymerGas.Thermal.plain_ratio

#check PolymerGas.Thermal.plain_regular
#print PolymerGas.Thermal.plain_regular
#print axioms PolymerGas.Thermal.plain_regular

#check PolymerGas.Thermal.plain_steps_eq
#print PolymerGas.Thermal.plain_steps_eq
#print axioms PolymerGas.Thermal.plain_steps_eq

#check PolymerGas.Thermal.plain_weights
#print PolymerGas.Thermal.plain_weights
#print axioms PolymerGas.Thermal.plain_weights

#check PolymerGas.Thermal.powerTrace_coe
#print PolymerGas.Thermal.powerTrace_coe
#print axioms PolymerGas.Thermal.powerTrace_coe

#check PolymerGas.Thermal.powerTrace_pos
#print PolymerGas.Thermal.powerTrace_pos
#print axioms PolymerGas.Thermal.powerTrace_pos

#check PolymerGas.Thermal.power_domination
#print PolymerGas.Thermal.power_domination
#print axioms PolymerGas.Thermal.power_domination

#check PolymerGas.Thermal.power_weights
#print PolymerGas.Thermal.power_weights
#print axioms PolymerGas.Thermal.power_weights

#check PolymerGas.Thermal.probability_domination
#print PolymerGas.Thermal.probability_domination
#print axioms PolymerGas.Thermal.probability_domination

#check PolymerGas.Thermal.project_aligned_owner
#print PolymerGas.Thermal.project_aligned_owner
#print axioms PolymerGas.Thermal.project_aligned_owner

#check PolymerGas.Thermal.project_inj
#print PolymerGas.Thermal.project_inj
#print axioms PolymerGas.Thermal.project_inj

#check PolymerGas.Thermal.project_owner
#print PolymerGas.Thermal.project_owner
#print axioms PolymerGas.Thermal.project_owner

#check PolymerGas.Thermal.project_span
#print PolymerGas.Thermal.project_span
#print axioms PolymerGas.Thermal.project_span

#check PolymerGas.Thermal.purity_expansion
#print PolymerGas.Thermal.purity_expansion
#print axioms PolymerGas.Thermal.purity_expansion

#check PolymerGas.Thermal.purity_lower
#print PolymerGas.Thermal.purity_lower
#print axioms PolymerGas.Thermal.purity_lower

#check PolymerGas.Thermal.purity_trace
#print PolymerGas.Thermal.purity_trace
#print axioms PolymerGas.Thermal.purity_trace

#check PolymerGas.Thermal.quantum_tail
#print PolymerGas.Thermal.quantum_tail
#print axioms PolymerGas.Thermal.quantum_tail

#check PolymerGas.Thermal.repeated_step
#print PolymerGas.Thermal.repeated_step
#print axioms PolymerGas.Thermal.repeated_step

#check PolymerGas.Thermal.sheet_owner
#print PolymerGas.Thermal.sheet_owner
#print axioms PolymerGas.Thermal.sheet_owner

#check PolymerGas.Thermal.sheet_projects
#print PolymerGas.Thermal.sheet_projects
#print axioms PolymerGas.Thermal.sheet_projects

#check PolymerGas.Thermal.sheet_value
#print PolymerGas.Thermal.sheet_value
#print axioms PolymerGas.Thermal.sheet_value

#check PolymerGas.Thermal.sheets_bijective
#print PolymerGas.Thermal.sheets_bijective
#print axioms PolymerGas.Thermal.sheets_bijective

#check PolymerGas.Thermal.short_sum
#print PolymerGas.Thermal.short_sum
#print axioms PolymerGas.Thermal.short_sum

#check PolymerGas.Thermal.spanning_bands
#print PolymerGas.Thermal.spanning_bands
#print axioms PolymerGas.Thermal.spanning_bands

#check PolymerGas.Thermal.spanning_exit
#print PolymerGas.Thermal.spanning_exit
#print axioms PolymerGas.Thermal.spanning_exit

#check PolymerGas.Thermal.spectral_normalize
#print PolymerGas.Thermal.spectral_normalize
#print axioms PolymerGas.Thermal.spectral_normalize

#check PolymerGas.Thermal.spectral_power
#print PolymerGas.Thermal.spectral_power
#print axioms PolymerGas.Thermal.spectral_power

#check PolymerGas.Thermal.spectral_scale
#print PolymerGas.Thermal.spectral_scale
#print axioms PolymerGas.Thermal.spectral_scale

#check PolymerGas.Thermal.spectral_trace
#print PolymerGas.Thermal.spectral_trace
#print axioms PolymerGas.Thermal.spectral_trace

#check PolymerGas.Thermal.step_at_mesh
#print PolymerGas.Thermal.step_at_mesh
#print axioms PolymerGas.Thermal.step_at_mesh

#check PolymerGas.Thermal.step_psd
#print PolymerGas.Thermal.step_psd
#print axioms PolymerGas.Thermal.step_psd

#check PolymerGas.Thermal.step_state
#print PolymerGas.Thermal.step_state
#print axioms PolymerGas.Thermal.step_state

#check PolymerGas.Thermal.tail_criterion
#print PolymerGas.Thermal.tail_criterion
#print axioms PolymerGas.Thermal.tail_criterion

#check PolymerGas.Thermal.timed_tail
#print PolymerGas.Thermal.timed_tail
#print axioms PolymerGas.Thermal.timed_tail

#check PolymerGas.Thermal.trace_moment
#print PolymerGas.Thermal.trace_moment
#print axioms PolymerGas.Thermal.trace_moment

#check PolymerGas.Thermal.trace_repeat
#print PolymerGas.Thermal.trace_repeat
#print axioms PolymerGas.Thermal.trace_repeat

#check PolymerGas.Thermal.tuple_band
#print PolymerGas.Thermal.tuple_band
#print axioms PolymerGas.Thermal.tuple_band

#check PolymerGas.Thermal.two_sheets
#print PolymerGas.Thermal.two_sheets
#print axioms PolymerGas.Thermal.two_sheets

#check PolymerGas.Thermal.uniform_plain
#print PolymerGas.Thermal.uniform_plain
#print axioms PolymerGas.Thermal.uniform_plain

#check PolymerGas.Thermal.uniform_refined
#print PolymerGas.Thermal.uniform_refined
#print axioms PolymerGas.Thermal.uniform_refined

#check PolymerGas.Thermal.uniform_width
#print PolymerGas.Thermal.uniform_width
#print axioms PolymerGas.Thermal.uniform_width

#check PolymerGas.Thermal.weight_congr
#print PolymerGas.Thermal.weight_congr
#print axioms PolymerGas.Thermal.weight_congr

open Cubical Activity Gas Pressure Cluster Filter Topology Matrix

section
-- Quotient and seam cases, including M not divisible by the number of blocks.
example : width (8*3) 8 7 = 3 := uniform_width _
example : width (1*1) 1 0 = 1 := uniform_width _

example : Durations 1 (zTime (1/2) 0) (1/2) 1 ∧ Durations 1 (xTime (1/2) 0) (1/2) 1 := by
  simpa using uniform_refined (b := 1) (a := 1) (n := 0) (τ := 1) (t := 1/2)
    (by norm_num) (by decide) rfl (by norm_num)

example : Durations 1 (fun _ : ZMod 1 => (2:ℝ)) 2 1 := by
  simpa using uniform_plain (b := 1) (a := 1) (τ := 1) (t := 2)
    (by norm_num) (by decide) (by norm_num)

-- The doubled circle need not have its block count equal to floor(β/τ).
example : ⌊(2*8*1*(3/2) : ℝ)⌋₊ ≠ 2*8 := by norm_num

example : (1:ℝ)/2 ≤ ((17/9:ℕ):ℝ)*(9/17) ∧ ((17/9:ℕ):ℝ)*(9/17) ≤ 2*1 :=
  (comparison_mesh (M := 17) (L := 1) (m := 9) (β := 9) (τ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)).2.2

example : 8*1*(9/9) ≤ (9:ℕ) :=
  (comparison_mesh (M := 9) (L := 1) (m := 9) (β := 9) (τ := 1)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by decide)).2.1

example (D : ℕ) : ∀ᶠ L : ℕ in atTop, errorBound D (16*L) L ≤ 1/2 := by
  filter_upwards [cover_small D] with L hL
  exact (correction_le le_rfl hL.1).2

example : degeneracy 3 4 0 = 729 := by norm_num [degeneracy, Nat.choose]

example {b : ℝ} (hb : 0 < b) (ht : b ≤ threshold 5) :
    0 < 2 * degeneracy 4 5 1 * decayFactor 5 b ∧ 0 < decayRate 5 b :=
  ⟨(long_constants 4 5 1 (by decide) hb ht).1, (long_constants 4 5 1 (by decide) hb ht).2.1⟩
end

section
-- A repeated maximum and a zero eigenvalue.
example (j : Bool) :
    ((∑ _ : Bool, (1:ℝ)^(2+2)) / (∑ _ : Bool, (1:ℝ)^2)^2) *
        ((1:ℝ)^5 / (∑ _ : Bool, (1:ℝ)^5)) ≤ 1^2 / (∑ _ : Bool, (1:ℝ)^2) :=
  power_weights (fun _ : Bool => 1) (by simp) (by norm_num) (by norm_num) (by decide : 2 ≤ 5) j

example :
    let x := fun i : Bool => if i then (0:ℝ) else 2
    ((∑ i, x i ^ (1+1)) / (∑ i, x i ^ 1)^2) * (x true ^ 3 / (∑ i, x i ^ 3)) ≤
      x true ^ 1 / (∑ i, x i ^ 1) := by
  intro x
  exact power_weights x (by intro i; cases i <;> norm_num [x])
    (by norm_num [x]) (by norm_num [x]) (by decide : 1 ≤ 3) true

example : purityRatio (1 : Matrix Bool Bool ℂ) 2 = 1/2 := by
  norm_num [purityRatio,powerTrace,trace]

example : 1 ≤ 2*(1:ℝ) ∧ |(1:ℝ) - 1| ≤ 6*0 :=
  purity_lower (e := 0) (e' := 0) (by simp) (by simp) (by simp) (by norm_num)

example (n : ℕ) (x d f : ℂ) (h : x = d*f^n) :
    d * (d*f^(n+n)) = x^2 := by
  simpa using trace_repeat (x := x) (d := d) (f := f) (z := 0) (e := 0) (e' := 0)
    (y := d*f^(n+n)) n (by simpa using h) (by simp)

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : Duality.SpatialPair X Y p s) (u : HermitianData X p)
    (E : Set (X.Col p × X.Col (p+1+1)))

open scoped ComplexOrder in
example (c : ℝ) :
    probability X p E 0 ≤ c * probability X p E 0 :=
  probability_domination P E (by rw [smul_zero, sub_zero]; exact Matrix.PosSemidef.zero)

example (t : ℝ) (M : ℕ) [NeZero M] :
    (trace (stepState u t M ^ 2)).re = purityRatio (stepMatrix u t) M :=
  purity_trace (step_psd P u t) M

example (M : ℕ) [NeZero M] : 0 < powerTrace (stepMatrix u 0) M :=
  powerTrace_pos P u 0 le_rfl M
end

section
variable {b a B : ℕ} [NeZero b] [NeZero B] [NeZero a] (h : B = 2*b)
    (π : ZMod B →+* ZMod b) (ρ : ZMod (B*a) →+* ZMod (b*a))

example (x : ZMod b) : π (sheet B true x) = x := sheet_projects π _ _
example (x : ZMod b) : sheet B true x ≠ sheet B false x := by
  intro he
  have hh := congrArg ZMod.val he
  rw [sheet_value h,sheet_value h] at hh
  simp [NeZero.ne b] at hh

example (x : ZMod B) : ∃! c, sheet B c (π x) = x := two_sheets π h x

example (x : ZMod (b*a)) : (equalBlocks B a).owner (sheet (B*a) false x) =
    sheet B false ((equalBlocks b a).owner x) := sheet_owner h false x

example (i : ZMod (B*a)) : π ((equalBlocks B a).owner (slabIndex true i)) =
    (equalBlocks b a).owner (slabIndex true (ρ i)) := project_aligned_owner h π ρ true i

example : sheet 2 false (0 : ZMod 1) = 0 ∧ sheet 2 true (0 : ZMod 1) = 1 := by
  decide

-- Lifting the previous slab across zero changes the sheet.
example : sheet 16 false (0 : ZMod 8) - 1 = sheet 16 true (-1 : ZMod 8) := by decide

example : Span 1 (0 : ZMod 8) (-1) := ⟨-1,by norm_num,by norm_num,by simp⟩

example (x : ZMod B) : ∃! y, Span 0 x y ∧ π y = π x :=
  lift_band π (by have := NeZero.pos b; omega) x _ (Span.refl _ _)

example {L : ℕ} (hl : 0 < L) : 2 * (2 * (6*(L/8)) + 1) < 8*L := band_short le_rfl hl

example {L : ℕ} (hl : 0 < L) (hb : 8*L ≤ b) {x y z : ZMod B}
    (hy : Span (6*(L/8)) x y) (hz : Span (6*(L/8)) x z) :
    Nearby (π y) (π z) ↔ Nearby y z :=
  nearby_iff π (by have := band_short hb hl; omega) hy hz
end

section
variable {I : Type} [Fintype I] (K : I → I → ℂ) (z : I → ℂ)
example (n : ℕ) : lightCoeff K z (fun _ => 1) 0 n = 0 := by
  have h : ¬ ((n:ℝ) + 1 < 0) := not_lt.mpr (by positivity)
  simp [lightCoeff,h]

example (i : I) : interactions K 0 (fun _ => i) = ∅ := by
  ext e
  have he : e.1 = e.2 := by omega
  simp [interactions,mem_edges,he]

example (i : I) (u : Fin 2 → I) (h : ∀ j, u j = i) :
    connectedWeight K z u = connectedWeight K z (fun _ : Fin 2 => i) :=
  weight_congr K z K z 1 _ _ (by simp [h]) (by simp [h])

example (n : ℕ) (a : I → ℝ) (b : ℕ) (hl : TwoLifts K z a K z a b n) :
    lightCoeff K z a b n = 0 := by
  have he := lift_count K z a K z a b n hl
  exact add_left_cancel (show lightCoeff K z a b n + lightCoeff K z a b n =
    lightCoeff K z a b n + 0 by rw [add_zero]; exact he.symm)
end
end
