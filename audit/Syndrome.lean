import PolymerGas

open PolymerGas PolymerGas.Thermal
open scoped Classical
noncomputable section

#check PolymerGas.Thermal.Density
#print PolymerGas.Thermal.Density
#check PolymerGas.Thermal.RegularGrid
#print PolymerGas.Thermal.RegularGrid
#check PolymerGas.Thermal.Slice
#print PolymerGas.Thermal.Slice
#check PolymerGas.Thermal.Slice.good
#print PolymerGas.Thermal.Slice.good
#check PolymerGas.Thermal.Slice.op
#print PolymerGas.Thermal.Slice.op
#check PolymerGas.Thermal.Slice.weight
#print PolymerGas.Thermal.Slice.weight
#check PolymerGas.Thermal.closedSum
#print PolymerGas.Thermal.closedSum
#check PolymerGas.Thermal.electricTest
#print PolymerGas.Thermal.electricTest
#check PolymerGas.Thermal.event
#print PolymerGas.Thermal.event
#check PolymerGas.Thermal.eventCoeff
#print PolymerGas.Thermal.eventCoeff
#check PolymerGas.Thermal.fullX
#print PolymerGas.Thermal.fullX
#check PolymerGas.Thermal.gibbsState
#print PolymerGas.Thermal.gibbsState
#check PolymerGas.Thermal.gibbsWeight
#print PolymerGas.Thermal.gibbsWeight
#check PolymerGas.Thermal.gridFactor
#print PolymerGas.Thermal.gridFactor
#check PolymerGas.Thermal.gridV
#print PolymerGas.Thermal.gridV
#check PolymerGas.Thermal.gridW
#print PolymerGas.Thermal.gridW
#check PolymerGas.Thermal.gridZ
#print PolymerGas.Thermal.gridZ
#check PolymerGas.Thermal.halfZ
#print PolymerGas.Thermal.halfZ
#check PolymerGas.Thermal.insertion
#print PolymerGas.Thermal.insertion
#check PolymerGas.Thermal.magneticTest
#print PolymerGas.Thermal.magneticTest
#check PolymerGas.Thermal.measured
#print PolymerGas.Thermal.measured
#check PolymerGas.Thermal.normalize
#print PolymerGas.Thermal.normalize
#check PolymerGas.Thermal.ordinary
#print PolymerGas.Thermal.ordinary
#check PolymerGas.Thermal.pick
#print PolymerGas.Thermal.pick
#check PolymerGas.Thermal.probability
#print PolymerGas.Thermal.probability
#check PolymerGas.Thermal.rawSum
#print PolymerGas.Thermal.rawSum
#check PolymerGas.Thermal.rawWeight
#print PolymerGas.Thermal.rawWeight
#check PolymerGas.Thermal.readCut
#print PolymerGas.Thermal.readCut
#check PolymerGas.Thermal.refineCircle
#print PolymerGas.Thermal.refineCircle
#check PolymerGas.Thermal.restrictedSum
#print PolymerGas.Thermal.restrictedSum
#check PolymerGas.Thermal.symPower
#print PolymerGas.Thermal.symPower
#check PolymerGas.Thermal.symState
#print PolymerGas.Thermal.symState
#check PolymerGas.Thermal.symStep
#print PolymerGas.Thermal.symStep
#check PolymerGas.Thermal.testOp
#print PolymerGas.Thermal.testOp
#check PolymerGas.Thermal.traceNorm
#print PolymerGas.Thermal.traceNorm
#check PolymerGas.Thermal.unmarked
#print PolymerGas.Thermal.unmarked
#check PolymerGas.Thermal.xTime
#print PolymerGas.Thermal.xTime
#check PolymerGas.Thermal.zTime
#print PolymerGas.Thermal.zTime

#check PolymerGas.Thermal.closed_cut
#print PolymerGas.Thermal.closed_cut
#print axioms PolymerGas.Thermal.closed_cut

#check PolymerGas.Thermal.coeff_sum
#print PolymerGas.Thermal.coeff_sum
#print axioms PolymerGas.Thermal.coeff_sum

#check PolymerGas.Thermal.continuous_traceNorm
#print PolymerGas.Thermal.continuous_traceNorm
#print axioms PolymerGas.Thermal.continuous_traceNorm

#check PolymerGas.Thermal.cut_plaquettes
#print PolymerGas.Thermal.cut_plaquettes
#print axioms PolymerGas.Thermal.cut_plaquettes

#check PolymerGas.Thermal.cut_trace
#print PolymerGas.Thermal.cut_trace
#print axioms PolymerGas.Thermal.cut_trace

#check PolymerGas.Thermal.cyclic_pair
#print PolymerGas.Thermal.cyclic_pair
#print axioms PolymerGas.Thermal.cyclic_pair

#check PolymerGas.Thermal.duration_totals
#print PolymerGas.Thermal.duration_totals
#print axioms PolymerGas.Thermal.duration_totals

#check PolymerGas.Thermal.event_adjoint
#print PolymerGas.Thermal.event_adjoint
#print axioms PolymerGas.Thermal.event_adjoint

#check PolymerGas.Thermal.event_compl
#print PolymerGas.Thermal.event_compl
#print axioms PolymerGas.Thermal.event_compl

#check PolymerGas.Thermal.event_empty
#print PolymerGas.Thermal.event_empty
#print axioms PolymerGas.Thermal.event_empty

#check PolymerGas.Thermal.event_fourier
#print PolymerGas.Thermal.event_fourier
#print axioms PolymerGas.Thermal.event_fourier

#check PolymerGas.Thermal.event_mul
#print PolymerGas.Thermal.event_mul
#print axioms PolymerGas.Thermal.event_mul

#check PolymerGas.Thermal.event_nonneg
#print PolymerGas.Thermal.event_nonneg
#print axioms PolymerGas.Thermal.event_nonneg

#check PolymerGas.Thermal.event_one
#print PolymerGas.Thermal.event_one
#print axioms PolymerGas.Thermal.event_one

#check PolymerGas.Thermal.event_outcome
#print PolymerGas.Thermal.event_outcome
#print axioms PolymerGas.Thermal.event_outcome

#check PolymerGas.Thermal.event_ratio
#print PolymerGas.Thermal.event_ratio
#print axioms PolymerGas.Thermal.event_ratio

#check PolymerGas.Thermal.event_raw
#print PolymerGas.Thermal.event_raw
#print axioms PolymerGas.Thermal.event_raw

#check PolymerGas.Thermal.event_single
#print PolymerGas.Thermal.event_single
#print axioms PolymerGas.Thermal.event_single

#check PolymerGas.Thermal.event_trace
#print PolymerGas.Thermal.event_trace
#print axioms PolymerGas.Thermal.event_trace

#check PolymerGas.Thermal.event_univ
#print PolymerGas.Thermal.event_univ
#print axioms PolymerGas.Thermal.event_univ

#check PolymerGas.Thermal.first_pair
#print PolymerGas.Thermal.first_pair
#print axioms PolymerGas.Thermal.first_pair

#check PolymerGas.Thermal.gibbs_density
#print PolymerGas.Thermal.gibbs_density
#print axioms PolymerGas.Thermal.gibbs_density

#check PolymerGas.Thermal.gridFactor_ne
#print PolymerGas.Thermal.gridFactor_ne
#print axioms PolymerGas.Thermal.gridFactor_ne

#check PolymerGas.Thermal.grid_sum
#print PolymerGas.Thermal.grid_sum
#print axioms PolymerGas.Thermal.grid_sum

#check PolymerGas.Thermal.grid_trace
#print PolymerGas.Thermal.grid_trace
#print axioms PolymerGas.Thermal.grid_trace

#check PolymerGas.Thermal.grid_weight
#print PolymerGas.Thermal.grid_weight
#print axioms PolymerGas.Thermal.grid_weight

#check PolymerGas.Thermal.half_cancel
#print PolymerGas.Thermal.half_cancel
#print axioms PolymerGas.Thermal.half_cancel

#check PolymerGas.Thermal.insertion_good
#print PolymerGas.Thermal.insertion_good
#print axioms PolymerGas.Thermal.insertion_good

#check PolymerGas.Thermal.insertion_link
#print PolymerGas.Thermal.insertion_link
#print axioms PolymerGas.Thermal.insertion_link

#check PolymerGas.Thermal.insertion_op
#print PolymerGas.Thermal.insertion_op
#print axioms PolymerGas.Thermal.insertion_op

#check PolymerGas.Thermal.magnetic_single
#print PolymerGas.Thermal.magnetic_single
#print axioms PolymerGas.Thermal.magnetic_single

#check PolymerGas.Thermal.marked_trace
#print PolymerGas.Thermal.marked_trace
#print axioms PolymerGas.Thermal.marked_trace

#check PolymerGas.Thermal.mask_electric
#print PolymerGas.Thermal.mask_electric
#print axioms PolymerGas.Thermal.mask_electric

#check PolymerGas.Thermal.mask_magnetic
#print PolymerGas.Thermal.mask_magnetic
#print axioms PolymerGas.Thermal.mask_magnetic

#check PolymerGas.Thermal.mask_weight
#print PolymerGas.Thermal.mask_weight
#print axioms PolymerGas.Thermal.mask_weight

#check PolymerGas.Thermal.measured_trace
#print PolymerGas.Thermal.measured_trace
#print axioms PolymerGas.Thermal.measured_trace

#check PolymerGas.Thermal.next_division
#print PolymerGas.Thermal.next_division
#print axioms PolymerGas.Thermal.next_division

#check PolymerGas.Thermal.normalize_density
#print PolymerGas.Thermal.normalize_density
#print axioms PolymerGas.Thermal.normalize_density

#check PolymerGas.Thermal.normalized_limit
#print PolymerGas.Thermal.normalized_limit
#print axioms PolymerGas.Thermal.normalized_limit

#check PolymerGas.Thermal.ordinary_good
#print PolymerGas.Thermal.ordinary_good
#print axioms PolymerGas.Thermal.ordinary_good

#check PolymerGas.Thermal.ordinary_op
#print PolymerGas.Thermal.ordinary_op
#print axioms PolymerGas.Thermal.ordinary_op

#check PolymerGas.Thermal.pick_product
#print PolymerGas.Thermal.pick_product
#print axioms PolymerGas.Thermal.pick_product

#check PolymerGas.Thermal.probability_bounds
#print PolymerGas.Thermal.probability_bounds
#print axioms PolymerGas.Thermal.probability_bounds

#check PolymerGas.Thermal.probability_limit
#print PolymerGas.Thermal.probability_limit
#print axioms PolymerGas.Thermal.probability_limit

#check PolymerGas.Thermal.ratio_limit
#print PolymerGas.Thermal.ratio_limit
#print axioms PolymerGas.Thermal.ratio_limit

#check PolymerGas.Thermal.raw_factor
#print PolymerGas.Thermal.raw_factor
#print axioms PolymerGas.Thermal.raw_factor

#check PolymerGas.Thermal.raw_split
#print PolymerGas.Thermal.raw_split
#print axioms PolymerGas.Thermal.raw_split

#check PolymerGas.Thermal.raw_univ
#print PolymerGas.Thermal.raw_univ
#print axioms PolymerGas.Thermal.raw_univ

#check PolymerGas.Thermal.real_coeff_nonzero
#print PolymerGas.Thermal.real_coeff_nonzero
#print axioms PolymerGas.Thermal.real_coeff_nonzero

#check PolymerGas.Thermal.refined_durations
#print PolymerGas.Thermal.refined_durations
#print axioms PolymerGas.Thermal.refined_durations

#check PolymerGas.Thermal.refined_sums
#print PolymerGas.Thermal.refined_sums
#print axioms PolymerGas.Thermal.refined_sums

#check PolymerGas.Thermal.refined_width
#print PolymerGas.Thermal.refined_width
#print axioms PolymerGas.Thermal.refined_width

#check PolymerGas.Thermal.sandwich_pow
#print PolymerGas.Thermal.sandwich_pow
#print axioms PolymerGas.Thermal.sandwich_pow

#check PolymerGas.Thermal.single_trace
#print PolymerGas.Thermal.single_trace
#print axioms PolymerGas.Thermal.single_trace

#check PolymerGas.Thermal.split_membership
#print PolymerGas.Thermal.split_membership
#print axioms PolymerGas.Thermal.split_membership

#check PolymerGas.Thermal.state_limit
#print PolymerGas.Thermal.state_limit
#print axioms PolymerGas.Thermal.state_limit

#check PolymerGas.Thermal.sym_density
#print PolymerGas.Thermal.sym_density
#print axioms PolymerGas.Thermal.sym_density

#check PolymerGas.Thermal.sym_limit
#print PolymerGas.Thermal.sym_limit
#print axioms PolymerGas.Thermal.sym_limit

#check PolymerGas.Thermal.sym_power
#print PolymerGas.Thermal.sym_power
#print axioms PolymerGas.Thermal.sym_power

#check PolymerGas.Thermal.sym_psd
#print PolymerGas.Thermal.sym_psd
#print axioms PolymerGas.Thermal.sym_psd

#check PolymerGas.Thermal.sym_trace
#print PolymerGas.Thermal.sym_trace
#print axioms PolymerGas.Thermal.sym_trace

#check PolymerGas.Thermal.syndrome_ratio
#print PolymerGas.Thermal.syndrome_ratio
#print axioms PolymerGas.Thermal.syndrome_ratio

#check PolymerGas.Thermal.test_kernel
#print PolymerGas.Thermal.test_kernel
#print axioms PolymerGas.Thermal.test_kernel

#check PolymerGas.Thermal.test_outcome
#print PolymerGas.Thermal.test_outcome
#print axioms PolymerGas.Thermal.test_outcome

#check PolymerGas.Thermal.test_single
#print PolymerGas.Thermal.test_single
#print axioms PolymerGas.Thermal.test_single

#check PolymerGas.Thermal.test_univ
#print PolymerGas.Thermal.test_univ
#print axioms PolymerGas.Thermal.test_univ

#check PolymerGas.Thermal.test_wave
#print PolymerGas.Thermal.test_wave
#print axioms PolymerGas.Thermal.test_wave

#check PolymerGas.Thermal.trace_norm_limit
#print PolymerGas.Thermal.trace_norm_limit
#print axioms PolymerGas.Thermal.trace_norm_limit

#check PolymerGas.Thermal.trace_normalize
#print PolymerGas.Thermal.trace_normalize
#print axioms PolymerGas.Thermal.trace_normalize

#check PolymerGas.Thermal.transfer_half
#print PolymerGas.Thermal.transfer_half
#print axioms PolymerGas.Thermal.transfer_half

#check PolymerGas.Thermal.two_cut_path
#print PolymerGas.Thermal.two_cut_path
#print axioms PolymerGas.Thermal.two_cut_path

#check PolymerGas.Thermal.unmarked_regular
#print PolymerGas.Thermal.unmarked_regular
#print axioms PolymerGas.Thermal.unmarked_regular

#check PolymerGas.Thermal.unmarked_steps
#print PolymerGas.Thermal.unmarked_steps
#print axioms PolymerGas.Thermal.unmarked_steps

#check PolymerGas.Thermal.unmarked_trace
#print PolymerGas.Thermal.unmarked_trace
#print axioms PolymerGas.Thermal.unmarked_trace

#check PolymerGas.Thermal.unrestricted_ne
#print PolymerGas.Thermal.unrestricted_ne
#print axioms PolymerGas.Thermal.unrestricted_ne

#check PolymerGas.Thermal.traceNorm_zero
#print PolymerGas.Thermal.traceNorm_zero
#print axioms PolymerGas.Thermal.traceNorm_zero

#print PolymerGas.Gas.coeff
#print PolymerGas.Gas.Xi
#print PolymerGas.Gas.magneticClass
#print PolymerGas.Gas.electricClass
#print PolymerGas.Duality.syndrome
#print PolymerGas.Quantum.starLabel
#print PolymerGas.Pressure.HermitianData
#print PolymerGas.Activity.Durations

open Matrix Quantum Duality Pressure Filter Topology Activity Spacetime
open scoped Matrix.Norms.L2Operator

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U X F : Matrix ι ι ℂ)

example : U * (U*X*U)^0 = (U^2*X)^0 * U := sandwich_pow _ _ 0
example : trace (F * (U*X*U)) = trace (U*F*U*X) := by simpa using cut_trace U X F 0
example : trace (F * (U*X*U)^2) = trace (U*F*U*X*(U^2*X)) := by
  simpa using cut_trace U X F 1
example : traceNorm (U - U) = 0 := by simp
example : traceNorm (0 : Matrix Empty Empty ℂ) = 0 := traceNorm_zero
example (h : trace U ≠ 0) : trace (normalize U) = 1 := trace_normalize h
end

-- Modulo three the two sign choices differ. The coefficient is evaluated at -e.
example : Fourier.transform 3 (eventCoeff (fun j => if j = 1 then 1 else 0)) (-1) =
    1 / (Real.sqrt 3 : ℂ) := by
  simpa using event_fourier (N := 3) (fun j => if j = 1 then 1 else 0) 1

example : Fourier.transform 3 (eventCoeff (fun j => if j = 1 then 1 else 0)) (-2) = 0 := by
  have he : (2 : ZMod 3) ≠ 1 := by decide
  simpa [he] using event_fourier (N := 3) (fun j => if j = 1 then 1 else 0) 2

example : Gas.coeff (eventCoeff (fun j : ZMod 3 => if j = 1 then 1 else 0)) 0 = 0 := by
  rw [event_raw]
  simp
example : eventCoeff (fun _ : ZMod 4 => 1) 2 = 0 := by
  rw [event_one]
  exact if_neg (by decide)
example : eventCoeff (fun _ : ZMod 1 => 1) 0 = 1 := by simp [event_one,Quantum.delta]

-- The minimal circle and both types of remainder in the block count.
example (τ : ℝ) : xTime τ 0 0 = 0 := by simp [xTime]
example (τ : ℝ) : zTime τ 0 1 = τ/2 := by simp [zTime]
example (τ : ℝ) : xTime τ 0 1 = τ := by simp [xTime]
example : (0 : ZMod 2) ∈ slices 2 (0 : ZMod 1) ∧ (1 : ZMod 2) ∈ slices 2 (0 : ZMod 1) :=
  first_pair (n := 0) le_rfl
example : (0 : ZMod 6) ∈ slices 6 (0 : ZMod 3) ∧ (1 : ZMod 6) ∈ slices 6 (0 : ZMod 3) :=
  first_pair (n := 4) (by decide)
example : width 6 3 0 = width 5 3 2 + 1 := refined_width (M := 5) (m := 3) (by decide) 0 (by decide)
example : width 7 3 0 = width 6 3 2 + 1 := refined_width (M := 6) (m := 3) (by decide) 0 (by decide)
example : width 8 3 2 = width 7 3 1 + 0 := refined_width (M := 7) (m := 3) (by decide) 2 (by decide)
example (t : ℝ) : (∑ i ∈ slices 6 (0 : ZMod 3), zTime t 4 i) =
    ∑ i ∈ slices 6 (0 : ZMod 3), xTime t 4 i := by
  have h := refined_sums (n := 4) (m := 3) (by decide) 0 t
  exact h.1.trans h.2.symm
example {τ : ℝ} (ht : 0 < τ) :
    Durations 1 (zTime τ 0) τ τ ∧ Durations 1 (xTime τ 0) τ τ := by
  simpa using refined_durations (n := 0) (m := 1) ht le_rfl
    (by rw [div_self ht.ne',Nat.floor_one]) le_rfl

section
variable {N k s : ℕ} [NeZero N] {X Y : Cellular (ZMod N)}
    (P : SpatialPair X Y (k+1) s) (u : HermitianData X (k+1))
    (E : Set (X.Col ((k:ℤ)+1) × X.Col ((k:ℤ)+1+1+1)))

example : event X (k+1) ∅ = 0 := event_empty

include P

example : event X (k+1) E * event X (k+1) E = event X (k+1) E := by
  rw [event_mul P,Set.inter_self]

example : event X (k+1) E * event X (k+1) Eᶜ = 0 := by
  rw [event_mul P,Set.inter_compl_self,event_empty]

example (β : ℝ) (hb : 0 ≤ β) : probability X (k+1) Set.univ
    (symState X (k+1) u.J u.K u.g u.f β 1) = 1 := by
  rw [probability,event_univ P,one_mul,(sym_density P u hb 1).2,Complex.one_re]

example : Density (gibbsState X (k+1) u.J u.K u.g u.f 0) := gibbs_density P u le_rfl

example (β : ℝ) (hb : 0 ≤ β) : restrictedSum u β 0 Set.univ ≠ 0 :=
  unrestricted_ne P u hb 0

example (β : ℝ) (hb : 0 ≤ β) :
    trace (event X (k+1) E * symState X (k+1) u.J u.K u.g u.f β 1) =
      restrictedSum u β 0 E / restrictedSum u β 0 Set.univ :=
  (syndrome_ratio P u hb 0 E).2.1

example (β : ℝ) (hb : 0 ≤ β) :
    Tendsto (fun n => (restrictedSum u β n E / restrictedSum u β n Set.univ).re)
      atTop (𝓝 (probability X (k+1) E (gibbsState X (k+1) u.J u.K u.g u.f β))) :=
  ratio_limit P u hb E

end

-- A zero power cannot be treated as a marked step.
example : trace ((1 : Matrix Unit Unit ℂ) * (0*1*0)^0) ≠
    trace ((0 : Matrix Unit Unit ℂ) * 1 * 0 * 1 * (0^2*1)^(0-1:ℕ)) := by simp

section
open Cubical
variable (L : ℕ) [NeZero L]

-- A physical four-dimensional torus, P = 2 and a non-binary clock.
example (β : ℝ) (hb : 0 ≤ β) :
    let u : HermitianData (torus (ZMod 3) 4 L) 1 :=
      ⟨fun _ => 1,fun _ => 1,fun _ _ => 0,fun _ _ => 0,
        by simp,by simp,by simp,by simp⟩
    restrictedSum (k := 0) u β 0 Set.univ ≠ 0 := by
  intro u
  exact unrestricted_ne (k := 0) (Point.gridPair 3 4 L 1 1 rfl) u hb 0

example (u : HermitianData (torus (ZMod 4) 4 L) 1) (β : ℝ) (hb : 0 ≤ β) :
    Tendsto (fun M => traceNorm (symState (torus (ZMod 4) 4 L) 1 u.J u.K u.g u.f β M -
      gibbsState (torus (ZMod 4) 4 L) 1 u.J u.K u.g u.f β)) atTop (𝓝 0) :=
  trace_norm_limit (Point.gridPair 4 4 L 1 1 rfl) u hb

end
end
