import PolymerGas

open PolymerGas

#check Quantum.average
#check Quantum.wave
#check Quantum.modes
#check Quantum.delta
#check Quantum.hamiltonian
#check Quantum.score
#check Quantum.Hx
#check Quantum.Hz
#check Quantum.Wpar
#check Quantum.Vpar
#check Quantum.Vperp
#check Quantum.Wperp
#check Quantum.horizontal
#check Quantum.vertical
#check Quantum.transfer
#check Spacetime.assemble
#check Spacetime.D
#check Trace.W
#check Trace.V

#check Quantum.mul_average
#check Quantum.pow_eigen
#check Quantum.average_eigen
#check Quantum.average_fixed_iff
#check Quantum.average_idempotent
#check Quantum.shift_pow
#check Quantum.clock_pow
#check Quantum.shift_period
#check Quantum.clock_period
#check Quantum.shift_wave
#check Quantum.star_wave
#check Quantum.star_projection
#check Quantum.plaquette_projection
#check Quantum.code_iff_projectors
#check Quantum.hamiltonian_eigen
#check Quantum.Hx_wave
#check Quantum.Hz_basis
#check Quantum.character_dot
#check Quantum.character_product
#check Quantum.wave_delta
#check Quantum.wave_resolution
#check Quantum.wave_kernel
#check Quantum.exp_mulVec
#check Quantum.Vperp_transform
#check Quantum.star_factor
#check Quantum.source_factor
#check Quantum.score_exp
#check Quantum.vertical_sum
#check Quantum.Hz_kernel
#check Quantum.Hx_kernel
#check Quantum.transfer_apply
#check Spacetime.D_horizontal
#check Spacetime.D_vertical
#check Spacetime.D_incidence
#check Spacetime.D_sq
#check Spacetime.D_one
#check Trace.path_power
#check Trace.cyclic_power
#check Trace.weight_assemble
#check Trace.slices
#check Trace.neutral

#print Quantum.mul_average
#print Quantum.pow_eigen
#print Quantum.average_eigen
#print Quantum.average_fixed_iff
#print Quantum.average_idempotent
#print Quantum.shift_pow
#print Quantum.clock_pow
#print Quantum.shift_period
#print Quantum.clock_period
#print Quantum.shift_wave
#print Quantum.star_wave
#print Quantum.star_projection
#print Quantum.plaquette_projection
#print Quantum.code_iff_projectors
#print Quantum.hamiltonian_eigen
#print Quantum.Hx_wave
#print Quantum.Hz_basis
#print Quantum.character_dot
#print Quantum.character_product
#print Quantum.wave_delta
#print Quantum.wave_resolution
#print Quantum.wave_kernel
#print Quantum.exp_mulVec
#print Quantum.Vperp_transform
#print Quantum.star_factor
#print Quantum.source_factor
#print Quantum.score_exp
#print Quantum.vertical_sum
#print Quantum.Hz_kernel
#print Quantum.Hx_kernel
#print Quantum.transfer_apply
#print Spacetime.D_horizontal
#print Spacetime.D_vertical
#print Spacetime.D_incidence
#print Spacetime.D_sq
#print Spacetime.D_one
#print Trace.path_power
#print Trace.cyclic_power
#print Trace.weight_assemble
#print Trace.slices
#print Trace.neutral

#print axioms Quantum.mul_average
#print axioms Quantum.pow_eigen
#print axioms Quantum.average_eigen
#print axioms Quantum.average_fixed_iff
#print axioms Quantum.average_idempotent
#print axioms Quantum.shift_pow
#print axioms Quantum.clock_pow
#print axioms Quantum.shift_period
#print axioms Quantum.clock_period
#print axioms Quantum.shift_wave
#print axioms Quantum.star_wave
#print axioms Quantum.star_projection
#print axioms Quantum.plaquette_projection
#print axioms Quantum.code_iff_projectors
#print axioms Quantum.hamiltonian_eigen
#print axioms Quantum.Hx_wave
#print axioms Quantum.Hz_basis
#print axioms Quantum.character_dot
#print axioms Quantum.character_product
#print axioms Quantum.wave_delta
#print axioms Quantum.wave_resolution
#print axioms Quantum.wave_kernel
#print axioms Quantum.exp_mulVec
#print axioms Quantum.Vperp_transform
#print axioms Quantum.star_factor
#print axioms Quantum.source_factor
#print axioms Quantum.score_exp
#print axioms Quantum.vertical_sum
#print axioms Quantum.Hz_kernel
#print axioms Quantum.Hx_kernel
#print axioms Quantum.transfer_apply
#print axioms Spacetime.D_horizontal
#print axioms Spacetime.D_vertical
#print axioms Spacetime.D_incidence
#print axioms Spacetime.D_sq
#print axioms Spacetime.D_one
#print axioms Trace.path_power
#print axioms Trace.cyclic_power
#print axioms Trace.weight_assemble
#print axioms Trace.slices
#print axioms Trace.neutral

-- The one-step trace has no independent intermediate ket.
example {I : Type} [Fintype I] [DecidableEq I] (T : Matrix I I ℂ) :
    Matrix.trace T = ∑ s : ZMod 1 → I, T (s 0) (s 0) := by
  simpa [show (1 : ZMod 1) = 0 by decide] using Trace.cyclic_power T 1

-- The two signs are distinct at a composite modulus.
example : ((-1 : ZMod 4) ^ 1 * 1 * ((-1) ^ 1 * (1 - 0))) = 1 ∧
    ((-1 : ZMod 4) ^ 2 * 1 * ((-1) ^ 2 * (1 - 0))) = 1 := by decide
