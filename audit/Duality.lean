import PolymerGas

open PolymerGas PolymerGas.Duality Matrix ZMod AddChar
open scoped Classical

/- Raw -/
#print scale
#check root_ne
#print root_ne
#print axioms root_ne
#check scale_ne
#print scale_ne
#print axioms scale_ne
#check scale_sq
#print scale_sq
#print axioms scale_sq
#print forward
#print reflected
#check edge_sum
#print edge_sum
#print axioms edge_sum
#check edge_product
#print edge_product
#print axioms edge_product
#check inverse_sum
#print inverse_sum
#print axioms inverse_sum
#check inverse_product
#print inverse_product
#print axioms inverse_product
#check raw_cross
#print raw_cross
#print axioms raw_cross
#check raw
#print raw
#print axioms raw

/- Reflection -/
#check reflect_transform
#print reflect_transform
#print axioms reflect_transform
#check reflected_twice
#print reflected_twice
#print axioms reflected_twice
#check twice_reflected
#print twice_reflected
#print axioms twice_reflected

/- Kernel -/
#check kernel_balance
#print kernel_balance
#print axioms kernel_balance

/- Normalization -/
#check scalar_balance
#print scalar_balance
#print axioms scalar_balance
#check prefactor_scale
#print prefactor_scale
#print axioms prefactor_scale
#check dual_prefactor_scale
#print dual_prefactor_scale
#print axioms dual_prefactor_scale
#check dual_admissible
#print dual_admissible
#print axioms dual_admissible
#check kernel_image
#print kernel_image
#print axioms kernel_image

/- Paired -/
#print checkW
#print checkV
#check paired_dot
#print paired_dot
#print axioms paired_dot
#check paired_weight
#print paired_weight
#print axioms paired_weight
#check paired_partition
#print paired_partition
#print axioms paired_partition
#check paired_prefactor
#print paired_prefactor
#print axioms paired_prefactor
#check paired_kernel
#print paired_kernel
#print axioms paired_kernel
#check raw_duality
#print raw_duality
#print axioms raw_duality

/- Fourier -/
#check image_card
#print image_card
#print axioms image_card
#print reduced
#check denominator_ne
#print denominator_ne
#print axioms denominator_ne
#check bidual_weights
#print bidual_weights
#print axioms bidual_weights
#check paired_reduced
#print paired_reduced
#print axioms paired_reduced
#check normalized_duality
#print normalized_duality
#print axioms normalized_duality
#check fixed_charge
#print fixed_charge
#print axioms fixed_charge
#check normalized_fixed_charge
#print normalized_fixed_charge
#print axioms normalized_fixed_charge

/- Time -/
#print faceTime
#print slabTime
#check inverse_times
#print inverse_times
#print axioms inverse_times
#check endpoint
#print endpoint
#print axioms endpoint

/- Incidence -/
#check horizontal_entry
#print horizontal_entry
#print axioms horizontal_entry
#check missing_entry
#print missing_entry
#print axioms missing_entry
#check vertical_entry
#print vertical_entry
#print axioms vertical_entry
#check time_entry
#print time_entry
#print axioms time_entry

/- Pair -/
#print SpatialPair
#print SpatialPair.fieldPair
#print SpatialPair.fluxPair
#check SpatialPair.product_incidence
#print SpatialPair.product_incidence
#print axioms SpatialPair.product_incidence

/- Transport -/
#check transport_d
#print transport_d
#print axioms transport_d
#check transport_raw
#print transport_raw
#print axioms transport_raw

/- Factors -/
#check extract_factors
#print extract_factors
#print axioms extract_factors
#print factor
#check factor_prod
#print factor_prod
#print axioms factor_prod
#check scale_cell
#print scale_cell
#print axioms scale_cell
#check dual_normalization
#print dual_normalization
#print axioms dual_normalization

/- Weights -/
#print signIndex
#print signModes
#check signModes_twice
#print signModes_twice
#print axioms signModes_twice
#check signed_modes
#print signed_modes
#print axioms signed_modes
#check transform_factor
#print transform_factor
#print axioms transform_factor
#check Vperp_dual
#print Vperp_dual
#print axioms Vperp_dual
#check Wpar_dual
#print Wpar_dual
#print axioms Wpar_dual
#check Vpar_dual
#print Vpar_dual
#print axioms Vpar_dual
#check Wperp_dual
#print Wperp_dual
#print axioms Wperp_dual

/- Trotter -/
#print SpatialPair.dualJ
#print SpatialPair.dualK
#print SpatialPair.dualG
#print SpatialPair.dualH
#check SpatialPair.field_weight
#print SpatialPair.field_weight
#print axioms SpatialPair.field_weight
#check SpatialPair.flux_weight
#print SpatialPair.flux_weight
#print axioms SpatialPair.flux_weight
#check SpatialPair.trotter
#print SpatialPair.trotter
#print axioms SpatialPair.trotter

/- Grading -/
#print matching
#print physical
#print ofDual

/- The map x ↦ 2x on Z/4 has a nontrivial kernel. Use q = r = 1,
W = 1 and V = χ. The positive character in the raw sum yields χ(2x). -/
private theorem wave (a k : ZMod 4) :
    Fourier.transform 4 (fun x => stdAddChar (a*x)) k = if k=a then 2 else 0 := by
  have hc (x : ZMod 4) : stdAddChar (-(x*k)) * stdAddChar (a*x) = stdAddChar ((a-k)*x) := by
    rw [← map_add_eq_mul]
    congr 1
    ring
  have hs : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [Fourier.transform_apply]
  simp_rw [hc, Fourier.character_sum]
  by_cases h : k=a
  · subst k
    norm_num [hs]
  · norm_num [hs, sub_ne_zero.mpr (Ne.symm h), h]

example : ∑ x : ZMod 4, stdAddChar x * stdAddChar x = 0 := by
  simp_rw [← map_add_eq_mul, ← two_mul]
  rw [Fourier.character_sum]
  exact if_neg (by decide)

private noncomputable def testSum (sign : ZMod 4) : ℂ :=
  ∑ y : ZMod 4, stdAddChar y * Fourier.transform 4 (fun x => stdAddChar (1*x)) (sign*(2*y+1)) *
    Fourier.transform 4 (fun x => stdAddChar (0*x)) y

private theorem testSum_eq (sign : ZMod 4) : testSum sign = if sign = 1 then 4 else 0 := by
  unfold testSum
  simp_rw [wave]
  rw [Finset.sum_eq_single 0]
  · by_cases h : sign = 1 <;> norm_num [h]
  · intro y _ hy
    simp [hy]
  · simp

example : testSum (-1) = 0 ∧ testSum 1 = 4 := by
  rw [testSum_eq, testSum_eq, if_neg (by decide), if_pos rfl]
  exact ⟨rfl, rfl⟩

example : slabTime 3 3 0 = 2 ∧ slabTime 2 3 1 = 2 ∧
    faceTime 3 3 1 = 1 ∧ faceTime 2 3 1 = 2 := by decide

example : slabTime 3 1 0 = 0 ∧ slabTime 2 1 0 = 0 := by decide

private noncomputable def modeI (x : ZMod 4) : ℂ := if x = 1 then Complex.I else 0

example : signModes 0 modeI 3 = Complex.I ∧ signModes 1 modeI 3 = 0 := by
  change (if (-1 : ZMod 4)^1 * 3 = 1 then Complex.I else 0) = Complex.I ∧
    (if (-1 : ZMod 4)^2 * 3 = 1 then Complex.I else 0) = 0
  rw [if_pos (by decide), if_neg (by decide)]
  exact ⟨rfl, rfl⟩

/- Tie the numerical sign check directly to the library partition. -/
private def doubleMap : (Unit → ZMod 4) →ₗ[ZMod 4] (Unit → ZMod 4) :=
  (2 : ZMod 4) • LinearMap.id

private noncomputable def frequency (a : ZMod 4) (_ : Unit) (x : ZMod 4) : ℂ :=
  stdAddChar (a*x)

private theorem test_partition (sign : ZMod 4) :
    Gas.partition doubleMap (fun i x => forward (frequency 1) i (sign*x))
      (forward (frequency 0)) 1 1 = testSum sign := by
  unfold Gas.partition testSum
  let e : (Unit → ZMod 4) ≃ ZMod 4 :=
    ⟨fun f => f (), fun x _ => x, fun f => by ext u; cases u; rfl, fun _ => rfl⟩
  apply Fintype.sum_equiv e
  intro y
  unfold forward frequency
  simp [dotProduct, doubleMap, e]

example : Gas.partition doubleMap (frequency 0) (frequency 1) 1 1 = 0 ∧
    Gas.partition doubleMap (forward (frequency 1)) (forward (frequency 0)) 1 1 = 4 := by
  have adj (x y : Unit → ZMod 4) : doubleMap x ⬝ᵥ y = x ⬝ᵥ doubleMap y := by
    simp [dotProduct, doubleMap, mul_left_comm, mul_assoc]
  have h := raw doubleMap doubleMap (frequency 0) (frequency 1) 1 1 adj
  have hn := test_partition (-1)
  have hp := test_partition 1
  simp only [neg_one_mul, testSum_eq, if_neg (show (-1 : ZMod 4) ≠ 1 by decide)] at hn
  simp only [one_mul, testSum_eq] at hp
  exact ⟨((div_left_inj' (scale_ne 4 Unit)).mp h).trans hn, hp⟩

/- Spatial products of two and three circles. -/
private noncomputable abbrev torus2 := Spacetime.product (TimeCircle.circle (ZMod 4) 2) 2
#check (ofDual (Spacetime.productDual (TimeCircle.circle (ZMod 4) 2) 2) 0 0).trotter 1
#check (ofDual (Spacetime.productDual torus2 2) 0 1).trotter 3
