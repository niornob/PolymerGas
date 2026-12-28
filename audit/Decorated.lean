import PolymerGas

open PolymerGas

#print Spacetime.atCut
#print Spacetime.electric
#print Spacetime.magnetic
#print Trace.slab
#print Trace.contribution
#print Quantum.spectral
#print Quantum.twist
#print Quantum.twists
#print Quantum.Ue
#print Quantum.Um
#print Quantum.starLabel
#print Quantum.electricEigen

#check Trace.split_sum
#check Trace.cut_path_power
#check Trace.cyclic_cut
#check Spacetime.electric_pairing
#check Spacetime.electric_initial
#check Spacetime.electric_cycle
#check Spacetime.magnetic_closed
#check Spacetime.magnetic_cycle
#check Trace.contribution_assemble
#check Trace.transfer_slab
#check Trace.mul_shift_apply
#check Trace.signed_shift
#check Trace.spatial_entry
#check Trace.decorated_sum
#check Trace.magnetic_initial
#check Trace.spatial
#check Quantum.spectral_eigen
#check Quantum.Wpar_eq_lambda
#check Quantum.twist_eigen
#check Quantum.twists_eigen
#check Quantum.twists_action
#check Quantum.Um_kernel
#check Quantum.Ue_wave
#check Quantum.Ue_kernel
#check Trace.shift_mul_apply
#check Trace.background_entry
#check Trace.twisted_entry
#check Trace.background

#print Trace.split_sum
#print Trace.cut_path_power
#print Trace.cyclic_cut
#print Spacetime.electric_pairing
#print Spacetime.electric_initial
#print Spacetime.electric_cycle
#print Spacetime.magnetic_closed
#print Spacetime.magnetic_cycle
#print Trace.contribution_assemble
#print Trace.transfer_slab
#print Trace.mul_shift_apply
#print Trace.signed_shift
#print Trace.spatial_entry
#print Trace.decorated_sum
#print Trace.magnetic_initial
#print Trace.spatial
#print Quantum.spectral_eigen
#print Quantum.Wpar_eq_lambda
#print Quantum.twist_eigen
#print Quantum.twists_eigen
#print Quantum.twists_action
#print Quantum.Um_kernel
#print Quantum.Ue_wave
#print Quantum.Ue_kernel
#print Trace.shift_mul_apply
#print Trace.background_entry
#print Trace.twisted_entry
#print Trace.background

#print axioms Trace.split_sum
#print axioms Trace.cut_path_power
#print axioms Trace.cyclic_cut
#print axioms Spacetime.electric_pairing
#print axioms Spacetime.electric_initial
#print axioms Spacetime.electric_cycle
#print axioms Spacetime.magnetic_closed
#print axioms Spacetime.magnetic_cycle
#print axioms Trace.contribution_assemble
#print axioms Trace.transfer_slab
#print axioms Trace.mul_shift_apply
#print axioms Trace.signed_shift
#print axioms Trace.spatial_entry
#print axioms Trace.decorated_sum
#print axioms Trace.magnetic_initial
#print axioms Trace.spatial
#print axioms Quantum.spectral_eigen
#print axioms Quantum.Wpar_eq_lambda
#print axioms Quantum.twist_eigen
#print axioms Quantum.twists_eigen
#print axioms Quantum.twists_action
#print axioms Quantum.Um_kernel
#print axioms Quantum.Ue_wave
#print axioms Quantum.Ue_kernel
#print axioms Trace.shift_mul_apply
#print axioms Trace.background_entry
#print axioms Trace.twisted_entry
#print axioms Trace.background

-- The first matrix occupies the only edge at M = 1.
example {I : Type} [Fintype I] [DecidableEq I] (U T : Matrix I I ℂ) :
    Matrix.trace U = ∑ s : ZMod 1 → I, U (s 0) (s 0) := by
  simpa [show (1 : ZMod 1) = 0 by decide] using Trace.cyclic_cut U T 1

-- The two-step walk visits the swapped column before returning to its initial row.
example {I : Type} [Fintype I] [DecidableEq I] (U T : Matrix I I ℂ) :
    Matrix.trace (U * T) = ∑ s : ZMod 2 → I, U (s 0) (s 1) * T (s 1) (s 0) := by
  have he := Trace.cyclic_cut U T 2
  change Matrix.trace (U * T ^ 1) =
    ∑ s : Fin 2 → I, ∏ i : Fin 2, (if i = 0 then U else T) (s i) (s (i+1)) at he
  rw [pow_one] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fin.prod_univ_two]
  simp [show (1 : Fin 2) + 1 = 0 by decide]

-- A single horizontal layer contributes precisely its spatial pairing.
example {I : Type} [Fintype I] {R : Type} [CommRing R] (M : ℕ) [NeZero M]
    (f : ZMod M → I → R) (v : I → R) :
    ∑ u : ZMod M × I, f u.1 u.2 * (if u.1 = 0 then v u.2 else 0) =
      ∑ i, f 0 i * v i := by
  rw [Fintype.sum_prod_type]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

-- Composite modulus with nonzero shift. A single missing parity factor would fail here.
example : (2 + (-1 : ZMod 4) ^ 1 * (0 + (-1) ^ 1 * 1 - 0)) = 3 ∧
    (2 + (-1 : ZMod 4) ^ 2 * (0 + (-1) ^ 2 * 1 - 0)) = 3 := by decide
