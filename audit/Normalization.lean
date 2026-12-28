import PolymerGas

open PolymerGas PolymerGas.Activity
open scoped Classical
noncomputable section

#check PolymerGas.Activity.Cohomology
#check PolymerGas.Activity.reduced
#check PolymerGas.Activity.factorCost
#check PolymerGas.Activity.energy
#check PolymerGas.Activity.factorLog
#check PolymerGas.Activity.traceLog
#check PolymerGas.Activity.pressureCost
#check PolymerGas.Activity.finitePressure
#check PolymerGas.Activity.Slabs
#check PolymerGas.Activity.initialData
#check PolymerGas.Activity.flatData
#check PolymerGas.Activity.evolve
#check PolymerGas.Activity.factor
#check PolymerGas.Activity.neutralGas
#check PolymerGas.Activity.neutralTrace
#check PolymerGas.Activity.remainder
#check PolymerGas.Activity.regrouped
#check PolymerGas.Activity.fieldLog
#check PolymerGas.Activity.spatialEquiv
#check PolymerGas.Activity.zeroMode

#check PolymerGas.Activity.spatial_quotient
#print PolymerGas.Activity.spatial_quotient
#print axioms PolymerGas.Activity.spatial_quotient

#check PolymerGas.Activity.vertical_count
#print PolymerGas.Activity.vertical_count
#print axioms PolymerGas.Activity.vertical_count

#check PolymerGas.Activity.reduced_mul
#print PolymerGas.Activity.reduced_mul
#print axioms PolymerGas.Activity.reduced_mul

#check PolymerGas.Activity.density_control
#print PolymerGas.Activity.density_control
#print axioms PolymerGas.Activity.density_control

#check PolymerGas.Activity.coupling_sum
#print PolymerGas.Activity.coupling_sum
#print axioms PolymerGas.Activity.coupling_sum

#check PolymerGas.Activity.factor_cost
#print PolymerGas.Activity.factor_cost
#print axioms PolymerGas.Activity.factor_cost

#check PolymerGas.Activity.factor_exp
#print PolymerGas.Activity.factor_exp
#print axioms PolymerGas.Activity.factor_exp

#check PolymerGas.Activity.trace_exp
#print PolymerGas.Activity.trace_exp
#print axioms PolymerGas.Activity.trace_exp

#check PolymerGas.Activity.field_zero
#print PolymerGas.Activity.field_zero
#print axioms PolymerGas.Activity.field_zero

#check PolymerGas.Activity.finite_log
#print PolymerGas.Activity.finite_log
#print axioms PolymerGas.Activity.finite_log

#check PolymerGas.Activity.trace_log_bound
#print PolymerGas.Activity.trace_log_bound
#print axioms PolymerGas.Activity.trace_log_bound

#check PolymerGas.Activity.extended_pressure
#print PolymerGas.Activity.extended_pressure
#print axioms PolymerGas.Activity.extended_pressure

#check PolymerGas.Activity.flat_count
#print PolymerGas.Activity.flat_count
#print axioms PolymerGas.Activity.flat_count

#check PolymerGas.Activity.cohomology_pos
#print PolymerGas.Activity.cohomology_pos
#print axioms PolymerGas.Activity.cohomology_pos

#check PolymerGas.Activity.flat_data_count
#print PolymerGas.Activity.flat_data_count
#print axioms PolymerGas.Activity.flat_data_count

#check PolymerGas.Activity.flat_iff
#print PolymerGas.Activity.flat_iff
#print axioms PolymerGas.Activity.flat_iff

#check PolymerGas.Activity.slab_closed
#print PolymerGas.Activity.slab_closed
#print axioms PolymerGas.Activity.slab_closed

#check PolymerGas.Activity.evolve_zero
#print PolymerGas.Activity.evolve_zero
#print axioms PolymerGas.Activity.evolve_zero

#check PolymerGas.Activity.evolve_flat
#print PolymerGas.Activity.evolve_flat
#print axioms PolymerGas.Activity.evolve_flat

#check PolymerGas.Activity.evolve_unique
#print PolymerGas.Activity.evolve_unique
#print axioms PolymerGas.Activity.evolve_unique

#check PolymerGas.Activity.normalization
#print PolymerGas.Activity.normalization
#print axioms PolymerGas.Activity.normalization

#check PolymerGas.Activity.gas_ratio
#print PolymerGas.Activity.gas_ratio
#print axioms PolymerGas.Activity.gas_ratio

#check PolymerGas.Activity.real_pair_kernel
#print PolymerGas.Activity.real_pair_kernel
#print axioms PolymerGas.Activity.real_pair_kernel

#check PolymerGas.Activity.origin_real
#print PolymerGas.Activity.origin_real
#print axioms PolymerGas.Activity.origin_real

#check PolymerGas.Activity.connected_real
#print PolymerGas.Activity.connected_real
#print axioms PolymerGas.Activity.connected_real

#check PolymerGas.Activity.cluster_real
#print PolymerGas.Activity.cluster_real
#print axioms PolymerGas.Activity.cluster_real

#check PolymerGas.Activity.regrouped_real
#print PolymerGas.Activity.regrouped_real
#print axioms PolymerGas.Activity.regrouped_real

#check PolymerGas.Activity.real_factorLog
#print PolymerGas.Activity.real_factorLog
#print axioms PolymerGas.Activity.real_factorLog

#check PolymerGas.Activity.real_trace
#print PolymerGas.Activity.real_trace
#print axioms PolymerGas.Activity.real_trace

#check PolymerGas.Activity.real_gas
#print PolymerGas.Activity.real_gas
#print axioms PolymerGas.Activity.real_gas

#check PolymerGas.Activity.static_electric
#print PolymerGas.Activity.static_electric
#print axioms PolymerGas.Activity.static_electric

#check PolymerGas.Activity.static_perp
#print PolymerGas.Activity.static_perp
#print axioms PolymerGas.Activity.static_perp

#check PolymerGas.Activity.static_magnetic
#print PolymerGas.Activity.static_magnetic
#print axioms PolymerGas.Activity.static_magnetic

#check PolymerGas.Activity.delta_conj
#print PolymerGas.Activity.delta_conj
#print axioms PolymerGas.Activity.delta_conj

#check PolymerGas.Activity.par_conj
#print PolymerGas.Activity.par_conj
#print axioms PolymerGas.Activity.par_conj

#check PolymerGas.Activity.static_V
#print PolymerGas.Activity.static_V
#print axioms PolymerGas.Activity.static_V

#check PolymerGas.Activity.static_W
#print PolymerGas.Activity.static_W
#print axioms PolymerGas.Activity.static_W

#check PolymerGas.Activity.electric_conj
#print PolymerGas.Activity.electric_conj
#print axioms PolymerGas.Activity.electric_conj

#check PolymerGas.Activity.Stable.expansion
#print PolymerGas.Activity.Stable.expansion
#print axioms PolymerGas.Activity.Stable.expansion

#check PolymerGas.Activity.slab_count
#print PolymerGas.Activity.slab_count
#print axioms PolymerGas.Activity.slab_count

#check PolymerGas.Activity.field_exp
#print PolymerGas.Activity.field_exp
#print axioms PolymerGas.Activity.field_exp

#check PolymerGas.Activity.field_cost
#print PolymerGas.Activity.field_cost
#print axioms PolymerGas.Activity.field_cost

#check PolymerGas.Activity.source_product
#print PolymerGas.Activity.source_product
#print axioms PolymerGas.Activity.source_product

#check PolymerGas.Activity.spatial_count
#print PolymerGas.Activity.spatial_count
#print axioms PolymerGas.Activity.spatial_count

#check PolymerGas.Activity.real_electric
#print PolymerGas.Activity.real_electric
#print axioms PolymerGas.Activity.real_electric

#check PolymerGas.Activity.real_magnetic
#print PolymerGas.Activity.real_magnetic
#print axioms PolymerGas.Activity.real_magnetic

#check PolymerGas.Activity.electric_slab
#print PolymerGas.Activity.electric_slab
#print axioms PolymerGas.Activity.electric_slab

#check PolymerGas.Activity.magnetic_slice
#print PolymerGas.Activity.magnetic_slice
#print axioms PolymerGas.Activity.magnetic_slice

#check PolymerGas.Activity.static_pair
#print PolymerGas.Activity.static_pair
#print axioms PolymerGas.Activity.static_pair

#check PolymerGas.Activity.horizontal_primitive
#print PolymerGas.Activity.horizontal_primitive
#print axioms PolymerGas.Activity.horizontal_primitive

#check PolymerGas.Activity.static_dot
#print PolymerGas.Activity.static_dot
#print axioms PolymerGas.Activity.static_dot

#check PolymerGas.Activity.torus_cohomology
#print PolymerGas.Activity.torus_cohomology
#print axioms PolymerGas.Activity.torus_cohomology

#check PolymerGas.Activity.torus_cell_bound
#print PolymerGas.Activity.torus_cell_bound
#print axioms PolymerGas.Activity.torus_cell_bound

#check PolymerGas.Activity.slab_zero_factor
#print PolymerGas.Activity.slab_zero_factor
#print axioms PolymerGas.Activity.slab_zero_factor

#check PolymerGas.Activity.slice_zero_factor
#print PolymerGas.Activity.slice_zero_factor
#print axioms PolymerGas.Activity.slice_zero_factor

#check PolymerGas.Activity.source_zero_factor
#print PolymerGas.Activity.source_zero_factor
#print axioms PolymerGas.Activity.source_zero_factor

#check PolymerGas.Activity.threshold_half
#print PolymerGas.Activity.threshold_half
#print axioms PolymerGas.Activity.threshold_half

#check PolymerGas.Activity.Extended.step_half
#print PolymerGas.Activity.Extended.step_half
#print axioms PolymerGas.Activity.Extended.step_half

#check PolymerGas.Activity.exp_linear
#print PolymerGas.Activity.exp_linear
#print axioms PolymerGas.Activity.exp_linear

#check PolymerGas.Activity.mode_log
#print PolymerGas.Activity.mode_log
#print axioms PolymerGas.Activity.mode_log

#check PolymerGas.Activity.zero_product
#print PolymerGas.Activity.zero_product
#print axioms PolymerGas.Activity.zero_product

#check PolymerGas.Activity.time_product
#print PolymerGas.Activity.time_product
#print axioms PolymerGas.Activity.time_product

#check PolymerGas.Activity.prefactor_power
#print PolymerGas.Activity.prefactor_power
#print axioms PolymerGas.Activity.prefactor_power

open Cubical Quantum

example (X : Cellular (ZMod 4)) (p : ℤ) :
    Nat.card (LinearMap.ker ((Spacetime.product X 1).d p)) =
      Nat.card (Cohomology X p) * 4 ^ Fintype.card (X.cell p) := by
  simpa only [one_mul] using flat_count X p 1

example (X : Cellular (ZMod 4)) (p : ℤ) (n : ZMod 2 → X.Col p)
    (u : X.Col (p+1)) :
    evolve X p n u 1 = u - (-1 : ZMod 4)^(p+1).natAbs • X.d p (n 0) := by
  simp [evolve,arc,show (1 : ZMod 2).val = 1 by decide]

example (X : Cellular (ZMod 4)) (p : ℤ) :
    Nat.card (Slabs X p 1) * Nat.card (LinearMap.range (X.d p)) =
      Nat.card (ZMod 1 → X.Col p) :=
  slab_count (X.d p) 1

example : Nat.card (Cohomology (torus (ZMod 4) 4 1) 1) = 4096 := by
  exact torus_cohomology 4 4 1 0

example (t J : ℂ) :
    Gas.coeff (Vperp t J : ZMod 4 → ℂ) 0 = Complex.exp (t*J) / 4 := by
  simpa using slab_zero_factor (N := 4) t J

example (t J : ℂ) : Wpar t J (0 : ZMod 4) = Complex.exp (t*J) :=
  slice_zero_factor t J

example (g : ZMod 4 → ℂ) (t : ℂ) :
    Wperp 1 t g 0 = Gas.coeff (Vpar t g) 0 := source_zero_factor _ _ _

example (g : ZMod 4 → ℂ) (t : ℂ) :
    Wperp 2 t g 0 = Gas.coeff (Vpar t g) 0 := source_zero_factor _ _ _

example (β : ℝ) :
    fieldLog 7 β (fun _ : Fin 3 => (0 : ZMod 4 → ℂ)) = 0 := field_zero _ _

example (t : ℝ) (x : ZMod 4) (hx : x ≠ 0) :
    Gas.electric (Vpar t 0) x = 0 ∧ Gas.magnetic (Wperp 1 t 0) x = 0 := by
  simp [static_electric, static_magnetic,delta,hx]

example (D : ℕ) : threshold D < 1 := (threshold_half D).trans_lt (by norm_num)

set_option maxHeartbeats 600000 in
example {L : ℕ} [NeZero L] (hL : errorBound 4 1 L ≤ 1 / 2) :
    let T := TimeBlocks.balanced 1 1 le_rfl
    let β := duration (threshold 4 / 4) 1
    let J := fun _ : (torus (ZMod 4) 4 L).cell 1 => (1:ℝ)
    let K := fun _ : (torus (ZMod 4) 4 L).cell 3 => (1:ℝ)
    let P := finitePressure (k := 0) J K 0 0 T β
    P.im = 0 ∧ ‖P‖ ≤ pressureCost 4 4 0 1 β 1 0 := by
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
  refine ⟨?_,?_⟩
  · apply Complex.conj_eq_iff_im.mp
    rw [finitePressure,reduced,map_div₀,map_pow,map_natCast]
    erw [Complex.conj_eq_iff_im.mpr (origin_real (D := 4) (L := L) (k := 0) (q := 0) (by decide)
      (fun _ => 1) (fun _ => 1) hr hm le_rfl (fun _ => le_rfl) (fun _ => le_rfl) hL)]
    rfl
  · exact (density_control (D := 4) (L := L) (k := 0) (q := 0) (by decide) (fun _ => 1) (fun _ => 1)
      0 0 hr hm le_rfl (fun _ => le_rfl) (fun _ => le_rfl) (by simp) (by simp)
      (by simp) le_rfl (fun _ => le_rfl) (fun _ => le_rfl) hL).2.1

end
