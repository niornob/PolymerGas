import PolymerGas

open PolymerGas ZMod AddChar

#print Gas.magnetic
#print Gas.electric
#print Gas.coeff
#print Gas.partition
#print Gas.Xi
#print Gas.prefactor
#print Gas.wtM
#print Gas.wtE

#check Gas.magnetic_zero
#check Gas.electric_zero
#check Gas.electric_raw
#check Gas.coeff_factor
#check Gas.electric_expansion
#check Gas.magnetic_expansion
#check Gas.delta_product
#check Gas.magnetic_product
#check Gas.electric_product
#check Gas.raw_expansion
#check Gas.local_expansion
#check Gas.Xi_fiber
#check Gas.prefactor_ne_zero
#check Gas.dual_expansion
#check Gas.spacetime_partition

#print Gas.magnetic_zero
#print Gas.electric_zero
#print Gas.electric_raw
#print Gas.coeff_factor
#print Gas.electric_expansion
#print Gas.magnetic_expansion
#print Gas.delta_product
#print Gas.magnetic_product
#print Gas.electric_product
#print Gas.raw_expansion
#print Gas.local_expansion
#print Gas.Xi_fiber
#print Gas.prefactor_ne_zero
#print Gas.dual_expansion
#print Gas.spacetime_partition

#print axioms Gas.magnetic_zero
#print axioms Gas.electric_zero
#print axioms Gas.electric_raw
#print axioms Gas.coeff_factor
#print axioms Gas.electric_expansion
#print axioms Gas.magnetic_expansion
#print axioms Gas.delta_product
#print axioms Gas.magnetic_product
#print axioms Gas.electric_product
#print axioms Gas.raw_expansion
#print axioms Gas.local_expansion
#print axioms Gas.Xi_fiber
#print axioms Gas.prefactor_ne_zero
#print axioms Gas.dual_expansion
#print axioms Gas.spacetime_partition

-- Empty magnetic and electric index sets, with zero backgrounds.
example (D : (Empty → ZMod 4) → Empty → ZMod 4)
    (W V : Empty → ZMod 4 → ℂ) : Gas.partition D W V 0 0 = 1 := by
  simp [Gas.partition, dotProduct]

example (a b : Empty → ZMod 4) :
    (∏ i, Quantum.delta ((a - b) i)) = 1 := by
  rw [Gas.delta_product, if_pos (Subsingleton.elim _ _)]

-- At modulus four the positive character contributes to defect label three.
private theorem modes (a b : ℂ) (e : ZMod 4) :
    Fourier.transform 4 (fun x => a + b * stdAddChar x) (-e) =
      (if e = 0 then 2 * a else 0) + (if e = 3 then 2 * b else 0) := by
  have hh (x : ZMod 4) :
      stdAddChar (-(x * -e)) * (a + b * stdAddChar x) =
        stdAddChar (e * x) * a + stdAddChar ((e+1) * x) * b := by
    rw [add_mul, one_mul, map_add_eq_mul, mul_neg, neg_neg, mul_comm x e]
    ring
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he : e + 1 = 0 ↔ e = 3 := by
    exact (show ∀ z : ZMod 4, z + 1 = 0 ↔ z = 3 by decide) e
  rw [Fourier.transform_apply]
  simp_rw [hh, Finset.sum_add_distrib, ← Finset.sum_mul, Fourier.character_sum, he]
  norm_num [hs]
  split_ifs <;> ring

example (e : ZMod 4) :
    Fourier.transform 4 (fun x => 1 + 2 * stdAddChar x) (-e) =
      (if e = 0 then 2 else 0) + (if e = 3 then 4 else 0) := by
  rw [modes]
  norm_num

-- The zero mode can vanish even though the function is nonzero.
example : Fourier.transform 4 (fun x => stdAddChar x) 0 = 0 ∧
    Fourier.transform 4 (fun x => stdAddChar x) (-(3 : ZMod 4)) = 2 := by
  constructor
  · simpa [show (0 : ZMod 4) ≠ 3 by decide] using modes 0 1 0
  · simpa using modes 0 1 3

-- A magnetic weight can have zero constant term but nonzero raw sum.
example :
    Gas.partition (fun _ : Empty → ZMod 4 => (0 : Unit → ZMod 4))
      (fun _ x => if x = 0 then 0 else 1) (fun _ _ => 1) (fun _ => 1) 0 = 1 := by
  simp [Gas.partition, dotProduct]
  decide
