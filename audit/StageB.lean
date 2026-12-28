import PolymerGas

open PolymerGas

#check ZMod.stdAddChar_coe
#check Quantum.star_exponent
#check Quantum.plaquette_exponent
#check Quantum.checks_commute
#check Quantum.wt_basis
#check Quantum.plaquette_basis
#check Quantum.wilson_preserves
#check Quantum.thooft_preserves
#check Quantum.mixed
#check Quantum.shift_word
#check Quantum.clock_word
#check Quantum.wilson_boundary
#check Quantum.thooft_boundary
#check Quantum.wilson_fixed
#check Quantum.thooft_fixed
#check Quantum.wilson_class
#check Quantum.thooft_class
#check Quantum.spatialWT
#check Quantum.word_eq
#check Quantum.word_fixed
#check Quantum.shift_basis
#check Quantum.clock_basis
#check Quantum.shift_zero
#check Quantum.clock_zero
#check Quantum.shift_add
#check Quantum.clock_add
#check Quantum.shift_clock
#check Quantum.shift_clock_commute

#print Quantum.star_exponent
#print Quantum.plaquette_exponent
#print Quantum.checks_commute
#print Quantum.wt_basis
#print Quantum.plaquette_basis
#print Quantum.wilson_preserves
#print Quantum.thooft_preserves
#print Quantum.mixed
#print Quantum.shift_word
#print Quantum.clock_word
#print Quantum.wilson_boundary
#print Quantum.thooft_boundary
#print Quantum.wilson_fixed
#print Quantum.thooft_fixed
#print Quantum.wilson_class
#print Quantum.thooft_class
#print Quantum.spatialWT
#print Quantum.word_eq
#print Quantum.word_fixed
#print Quantum.shift_basis
#print Quantum.clock_basis
#print Quantum.shift_zero
#print Quantum.clock_zero
#print Quantum.shift_add
#print Quantum.clock_add
#print Quantum.shift_clock
#print Quantum.shift_clock_commute

#print axioms Quantum.star_exponent
#print axioms Quantum.plaquette_exponent
#print axioms Quantum.checks_commute
#print axioms Quantum.wt_basis
#print axioms Quantum.plaquette_basis
#print axioms Quantum.wilson_preserves
#print axioms Quantum.thooft_preserves
#print axioms Quantum.mixed
#print axioms Quantum.shift_word
#print axioms Quantum.clock_word
#print axioms Quantum.wilson_boundary
#print axioms Quantum.thooft_boundary
#print axioms Quantum.wilson_fixed
#print axioms Quantum.thooft_fixed
#print axioms Quantum.wilson_class
#print axioms Quantum.thooft_class
#print axioms Quantum.spatialWT
#print axioms Quantum.word_eq
#print axioms Quantum.word_fixed
#print axioms Quantum.shift_basis
#print axioms Quantum.clock_basis
#print axioms Quantum.shift_zero
#print axioms Quantum.clock_zero
#print axioms Quantum.shift_add
#print axioms Quantum.clock_add
#print axioms Quantum.shift_clock
#print axioms Quantum.shift_clock_commute

-- The two orders at j=r=1 have exponents 1 and 1+s.
example : (1 - (1 + 1) : ZMod 2) = 1 ∧ (1 - (1 + -1) : ZMod 2) = 1 := by decide
example : (1 - (1 + 1) : ZMod 3) = 2 ∧ (1 - (1 + -1) : ZMod 3) = 1 := by decide
example : (1 - (1 + 1) : ZMod 4) = 3 ∧ (1 - (1 + -1) : ZMod 4) = 1 := by decide

-- Coordinate decomposition also covers an empty set of cells.
example {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N] (f : ι → ZMod N) :
    ∑ i, (f i).val • (Pi.single i (1 : ZMod N) : ι → ZMod N) = f := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single j]
  · simp [nsmul_eq_mul]
  · intro i _ h
    simp [Ne.symm h]
  · simp
