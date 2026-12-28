import PolymerGas

open PolymerGas PolymerGas.Activity PolymerGas.Quantum PolymerGas.Gas
open scoped Classical
noncomputable section

#check PolymerGas.Activity.cut
#check PolymerGas.Activity.width
#check PolymerGas.Activity.incident
#check PolymerGas.Activity.Durations
#check PolymerGas.Activity.occupiedTime
#check PolymerGas.Activity.cost
#check PolymerGas.Activity.fineWeight
#check PolymerGas.Activity.horizontals
#check PolymerGas.Activity.verticals
#check PolymerGas.Activity.gridFaces
#check PolymerGas.Activity.occupied
#check PolymerGas.Activity.slices
#check PolymerGas.Activity.allowance
#check PolymerGas.Activity.step
#check PolymerGas.Activity.Matches
#check PolymerGas.Activity.column
#check PolymerGas.Activity.readSite
#check PolymerGas.Activity.HorizontalOn
#check PolymerGas.Activity.touched
#check PolymerGas.Activity.VerticalOn
#check PolymerGas.Activity.threshold
#check PolymerGas.Activity.duration
#check PolymerGas.Activity.budget
#check PolymerGas.Activity.Extended
#check PolymerGas.Activity.hitFactor
#check PolymerGas.Activity.growth
#check PolymerGas.Activity.SliceBound
#check PolymerGas.Activity.History
#check PolymerGas.Activity.siteMass

#check PolymerGas.Activity.width_eq
#print PolymerGas.Activity.width_eq
#print axioms PolymerGas.Activity.width_eq

#check PolymerGas.Activity.blocks_pos
#print PolymerGas.Activity.blocks_pos
#print axioms PolymerGas.Activity.blocks_pos

#check PolymerGas.Activity.block_duration
#print PolymerGas.Activity.block_duration
#print axioms PolymerGas.Activity.block_duration

#check PolymerGas.Activity.coarse_activity
#print PolymerGas.Activity.coarse_activity
#print axioms PolymerGas.Activity.coarse_activity

#check PolymerGas.Activity.column_convexity
#print PolymerGas.Activity.column_convexity
#print axioms PolymerGas.Activity.column_convexity

#check PolymerGas.Activity.charged_columns
#print PolymerGas.Activity.charged_columns
#print axioms PolymerGas.Activity.charged_columns

#check PolymerGas.Activity.vertical_total
#print PolymerGas.Activity.vertical_total
#print axioms PolymerGas.Activity.vertical_total

#check PolymerGas.Activity.projected_product
#print PolymerGas.Activity.projected_product
#print axioms PolymerGas.Activity.projected_product

#check PolymerGas.Activity.site_ext
#print PolymerGas.Activity.site_ext
#print axioms PolymerGas.Activity.site_ext

#check PolymerGas.Activity.block_degree
#print PolymerGas.Activity.block_degree
#print axioms PolymerGas.Activity.block_degree

#check PolymerGas.Activity.equal_steps
#print PolymerGas.Activity.equal_steps
#print axioms PolymerGas.Activity.equal_steps

#check PolymerGas.Activity.Durations.le
#print PolymerGas.Activity.Durations.le
#print axioms PolymerGas.Activity.Durations.le

#check PolymerGas.Activity.time_lower
#print PolymerGas.Activity.time_lower
#print axioms PolymerGas.Activity.time_lower

#check PolymerGas.Activity.cost_bound
#print PolymerGas.Activity.cost_bound
#print axioms PolymerGas.Activity.cost_bound

#check PolymerGas.Activity.horizontal_regroup
#print PolymerGas.Activity.horizontal_regroup
#print axioms PolymerGas.Activity.horizontal_regroup

#check PolymerGas.Activity.fine_norm
#print PolymerGas.Activity.fine_norm
#print axioms PolymerGas.Activity.fine_norm

#check PolymerGas.Activity.fine_activity
#print PolymerGas.Activity.fine_activity
#print axioms PolymerGas.Activity.fine_activity

#check PolymerGas.Activity.gridFaces_card
#print PolymerGas.Activity.gridFaces_card
#print axioms PolymerGas.Activity.gridFaces_card

#check PolymerGas.Activity.split_card
#print PolymerGas.Activity.split_card
#print axioms PolymerGas.Activity.split_card

#check PolymerGas.Activity.horizontal_support
#print PolymerGas.Activity.horizontal_support
#print axioms PolymerGas.Activity.horizontal_support

#check PolymerGas.Activity.vertical_support
#print PolymerGas.Activity.vertical_support
#print axioms PolymerGas.Activity.vertical_support

#check PolymerGas.Activity.horizontal_histories
#print PolymerGas.Activity.horizontal_histories
#print axioms PolymerGas.Activity.horizontal_histories

#check PolymerGas.Activity.normalize_mass
#print PolymerGas.Activity.normalize_mass
#print axioms PolymerGas.Activity.normalize_mass

#check PolymerGas.Activity.coeff_ne_zero
#print PolymerGas.Activity.coeff_ne_zero
#print axioms PolymerGas.Activity.coeff_ne_zero

#check PolymerGas.Activity.coeff_ratio
#print PolymerGas.Activity.coeff_ratio
#print axioms PolymerGas.Activity.coeff_ratio

#check PolymerGas.Activity.horizontal_coefficients
#print PolymerGas.Activity.horizontal_coefficients
#print axioms PolymerGas.Activity.horizontal_coefficients

#check PolymerGas.Activity.Wperp_coeff
#print PolymerGas.Activity.Wperp_coeff
#print axioms PolymerGas.Activity.Wperp_coeff

#check PolymerGas.Activity.sign_mass
#print PolymerGas.Activity.sign_mass
#print axioms PolymerGas.Activity.sign_mass

#check PolymerGas.Activity.magnetic_coefficients
#print PolymerGas.Activity.magnetic_coefficients
#print axioms PolymerGas.Activity.magnetic_coefficients

#check PolymerGas.Activity.length_bounds
#print PolymerGas.Activity.length_bounds
#print axioms PolymerGas.Activity.length_bounds

#check PolymerGas.Activity.coeff_mean
#print PolymerGas.Activity.coeff_mean
#print axioms PolymerGas.Activity.coeff_mean

#check PolymerGas.Activity.coeff_one
#print PolymerGas.Activity.coeff_one
#print axioms PolymerGas.Activity.coeff_one

#check PolymerGas.Activity.coeff_modes_mul
#print PolymerGas.Activity.coeff_modes_mul
#print axioms PolymerGas.Activity.coeff_modes_mul

#check PolymerGas.Activity.coeff_modes
#print PolymerGas.Activity.coeff_modes
#print axioms PolymerGas.Activity.coeff_modes

#check PolymerGas.Activity.coeff_mul_mass
#print PolymerGas.Activity.coeff_mul_mass
#print axioms PolymerGas.Activity.coeff_mul_mass

#check PolymerGas.Activity.coeff_power
#print PolymerGas.Activity.coeff_power
#print axioms PolymerGas.Activity.coeff_power

#check PolymerGas.Activity.mem_slices
#print PolymerGas.Activity.mem_slices
#print axioms PolymerGas.Activity.mem_slices

#check PolymerGas.Activity.slices_owner
#print PolymerGas.Activity.slices_owner
#print axioms PolymerGas.Activity.slices_owner

#check PolymerGas.Activity.cut_le_end
#print PolymerGas.Activity.cut_le_end
#print axioms PolymerGas.Activity.cut_le_end

#check PolymerGas.Activity.slices_card
#print PolymerGas.Activity.slices_card
#print axioms PolymerGas.Activity.slices_card

#check PolymerGas.Activity.slices_duration
#print PolymerGas.Activity.slices_duration
#print axioms PolymerGas.Activity.slices_duration

#check PolymerGas.Activity.allowance_one
#print PolymerGas.Activity.allowance_one
#print axioms PolymerGas.Activity.allowance_one

#check PolymerGas.Activity.initial_inj
#print PolymerGas.Activity.initial_inj
#print axioms PolymerGas.Activity.initial_inj

#check PolymerGas.Activity.column_average
#print PolymerGas.Activity.column_average
#print axioms PolymerGas.Activity.column_average

#check PolymerGas.Activity.column_mass
#print PolymerGas.Activity.column_mass
#print axioms PolymerGas.Activity.column_mass

#check PolymerGas.Activity.step_next
#print PolymerGas.Activity.step_next
#print axioms PolymerGas.Activity.step_next

#check PolymerGas.Activity.same_updates
#print PolymerGas.Activity.same_updates
#print axioms PolymerGas.Activity.same_updates

#check PolymerGas.Activity.block_constant
#print PolymerGas.Activity.block_constant
#print axioms PolymerGas.Activity.block_constant

#check PolymerGas.Activity.retained_persists
#print PolymerGas.Activity.retained_persists
#print axioms PolymerGas.Activity.retained_persists

#check PolymerGas.Activity.quiet_zero
#print PolymerGas.Activity.quiet_zero
#print axioms PolymerGas.Activity.quiet_zero

#check PolymerGas.Activity.read_column
#print PolymerGas.Activity.read_column
#print axioms PolymerGas.Activity.read_column

#check PolymerGas.Activity.cycle_step
#print PolymerGas.Activity.cycle_step
#print axioms PolymerGas.Activity.cycle_step

#check PolymerGas.Activity.read_nonzero
#print PolymerGas.Activity.read_nonzero
#print axioms PolymerGas.Activity.read_nonzero

#check PolymerGas.Activity.read_eq
#print PolymerGas.Activity.read_eq
#print axioms PolymerGas.Activity.read_eq

#check PolymerGas.Activity.read_inj
#print PolymerGas.Activity.read_inj
#print axioms PolymerGas.Activity.read_inj

#check PolymerGas.Activity.cycle_matches
#print PolymerGas.Activity.cycle_matches
#print axioms PolymerGas.Activity.cycle_matches

#check PolymerGas.Activity.threshold_lt_one
#print PolymerGas.Activity.threshold_lt_one
#print axioms PolymerGas.Activity.threshold_lt_one

#check PolymerGas.Activity.Extended.eps
#print PolymerGas.Activity.Extended.eps
#print axioms PolymerGas.Activity.Extended.eps

#check PolymerGas.Activity.Extended.duration_pos
#print PolymerGas.Activity.Extended.duration_pos
#print axioms PolymerGas.Activity.Extended.duration_pos

#check PolymerGas.Activity.Extended.half_cost
#print PolymerGas.Activity.Extended.half_cost
#print axioms PolymerGas.Activity.Extended.half_cost

#check PolymerGas.Activity.Extended.column_budget
#print PolymerGas.Activity.Extended.column_budget
#print axioms PolymerGas.Activity.Extended.column_budget

#check PolymerGas.Activity.Extended.per_site
#print PolymerGas.Activity.Extended.per_site
#print axioms PolymerGas.Activity.Extended.per_site

#check PolymerGas.Activity.Extended.slice_small
#print PolymerGas.Activity.Extended.slice_small
#print axioms PolymerGas.Activity.Extended.slice_small

#check PolymerGas.Activity.Extended.coarse_bound
#print PolymerGas.Activity.Extended.coarse_bound
#print axioms PolymerGas.Activity.Extended.coarse_bound

#check PolymerGas.Activity.support_activity
#print PolymerGas.Activity.support_activity
#print axioms PolymerGas.Activity.support_activity

#check PolymerGas.Activity.rooted_activity
#print PolymerGas.Activity.rooted_activity
#print axioms PolymerGas.Activity.rooted_activity

#check PolymerGas.Activity.scalar_kp
#print PolymerGas.Activity.scalar_kp
#print axioms PolymerGas.Activity.scalar_kp

#check PolymerGas.Activity.source_pair
#print PolymerGas.Activity.source_pair
#print axioms PolymerGas.Activity.source_pair

#check PolymerGas.Activity.slice_weights
#print PolymerGas.Activity.slice_weights
#print axioms PolymerGas.Activity.slice_weights

#check PolymerGas.Activity.history_bound
#print PolymerGas.Activity.history_bound
#print axioms PolymerGas.Activity.history_bound

#check PolymerGas.Activity.horizontal_total
#print PolymerGas.Activity.horizontal_total
#print axioms PolymerGas.Activity.horizontal_total

#check PolymerGas.Activity.coeff_series
#print PolymerGas.Activity.coeff_series
#print axioms PolymerGas.Activity.coeff_series

#check PolymerGas.Activity.coeff_tail
#print PolymerGas.Activity.coeff_tail
#print axioms PolymerGas.Activity.coeff_tail

#check PolymerGas.Activity.coeff_error
#print PolymerGas.Activity.coeff_error
#print axioms PolymerGas.Activity.coeff_error

#check PolymerGas.Activity.horizontal_error
#print PolymerGas.Activity.horizontal_error
#print axioms PolymerGas.Activity.horizontal_error

#check PolymerGas.Activity.vertical_zero
#print PolymerGas.Activity.vertical_zero
#print axioms PolymerGas.Activity.vertical_zero

#check PolymerGas.Activity.vertical_eq
#print PolymerGas.Activity.vertical_eq
#print axioms PolymerGas.Activity.vertical_eq

#check PolymerGas.Activity.vertical_norm
#print PolymerGas.Activity.vertical_norm
#print axioms PolymerGas.Activity.vertical_norm

#check PolymerGas.Activity.column_product
#print PolymerGas.Activity.column_product
#print axioms PolymerGas.Activity.column_product

#check PolymerGas.Activity.persistent_cost
#print PolymerGas.Activity.persistent_cost
#print axioms PolymerGas.Activity.persistent_cost

#check PolymerGas.Activity.free_column
#print PolymerGas.Activity.free_column
#print axioms PolymerGas.Activity.free_column

/- Both rounding endpoints and the one-block case. -/
example (m : ℕ) (hm : 0 < m) :
    m ≤ 2 * m * 1 ∧ (m + 1) * 1 ≤ 2 * m := by
  have hdiv : m / m = 1 := Nat.div_self (by omega)
  exact length_bounds m m 1 hm (le_rfl) (Or.inl hdiv.symm)

example :
    3 ≤ 2 * 2 * 2 ∧ (2 + 1) * 2 ≤ 2 * 3 := by
  exact length_bounds 3 2 2 (by omega) (by omega)
    (Or.inr ⟨by omega, by omega⟩)

example : width 7 1 0 = 7 := by decide
example : (slices 1 (0 : ZMod 1)).card = 1 := by rw [slices_card]; decide

example : (slices 5 (0 : ZMod 2)).card = 3 ∧ (slices 5 (1 : ZMod 2)).card = 2 := by
  rw [slices_card, slices_card]
  decide

example : (4 : ZMod 5) ∈ slices 5 (1 : ZMod 2) ∧ (4+1 : ZMod 5) ∈ slices 5 (0 : ZMod 2) := by
  rw [mem_slices, mem_slices]
  decide

example : Durations 1 (fun _ : ZMod 1 => 1) 1 1 := by
  simpa using equal_steps (M := 1) (m := 1) (β := 1) (τ := 1) (by norm_num)
    (by norm_num) (by norm_num) le_rfl

/- A character with exponent 1 is at label -1. -/
example (g : ZMod 5 → ℂ) : coeff (modes g) (-1) = g 1 := by rw [coeff_modes, neg_neg]

example (g : ZMod 5 → ℂ) (t : ℂ) :
    Wperp 0 t g 1 = coeff (Vpar t g) (-1) ∧ Wperp 1 t g 1 = coeff (Vpar t g) 1 := by
  simp [Wperp_coeff]

example (g : ZMod 4 → ℂ) :
    Fourier.transform 4 (Vpar 0 g) 0 ≠ 0 ∧
    (∑ e ∈ Finset.univ.erase (0 : ZMod 4), ‖electric (Vpar 0 g) e‖) ≤ 0 := by
  simpa using horizontal_coefficients g (t := 0) (s := ∑ i, ‖g i‖)
    le_rfl le_rfl (by simp)

example : ∃ c : ZMod 3 → ℂ, c 0 = 0 ∧
    ‖c 0 - 1‖ + ∑ j ∈ Finset.univ.erase (0 : ZMod 3), ‖c j‖ ≤ 1 :=
  ⟨fun _ => 0,rfl,by simp⟩

example {N : ℕ} [NeZero N] (s : ℝ) :
    (∑ f ∈ Finset.univ.erase (0 : Empty → ZMod N), ∏ i : Empty,
      ‖(fun _ : ZMod N => (1 : ℂ)) (f i)‖) ≤ Real.exp ((∑ _ : Empty, (0 : ℝ)) * s) - 1 :=
  horizontal_histories (fun _ _ => 1) (fun _ => 0) s (fun _ => rfl) (fun i => i.elim)

/- Two unequal steps, one of them zero, and an arbitrary translated column. -/
example (u : Bool → ZMod 4) (J : ℝ) :
    (∑ x : ZMod 4, Real.exp (-J * ∑ i, if x + u i = 0 then 0 else
        (if i then 1 else 0 : ℝ))) ≤ 1 + ((4 : ℝ)-1) * Real.exp (-1 * J) := by
  simpa using column_convexity (fun i : Bool => if i then 1 else 0) u 1 J
    (by norm_num) (by intro i; cases i <;> simp) (by simp)

example (x : ZMod 3 → ZMod 5) :
    step true x 0 = x 1 - x 0 ∧ step false x 0 = x 0 - x (-1) := by simp [step]

example (x : ZMod 1 → ZMod 3) : step true x 0 = 0 ∧ step false x 0 = 0 := by
  simp [step, Subsingleton.elim (1 : ZMod 1) 0]

example (t J : ℝ) : ‖electric (Vperp t J) (1 : ZMod 3)‖ = Real.exp (-J*t) := by
  rw [vertical_eq,vertical_norm,if_neg (by decide)]

example (D L : ℕ) [NeZero L] (q : ℤ) :
    Function.Bijective ((Cubical.primalGrid (ZMod 4) D L).coord q) :=
  Function.bijective_id

example (D L : ℕ) [NeZero L] (q : ℤ) :
    Function.Bijective ((Cubical.orientedGrid (ZMod 4) D L).coord q) :=
  (Cubical.gridCell (ZMod 4) D L q).symm.bijective

/- The sufficient region has a point with both species extended. -/
example : Extended 2 4 2 (threshold 4 / 2) 1 (duration (threshold 4 / 2) 1) 0 := by
  have hp : 0 < threshold 4 := by unfold threshold; positivity
  refine ⟨⟨by decide,by decide⟩,by norm_num,le_rfl,⟨by positivity,by push_cast; linarith⟩,
    le_rfl,?_⟩
  rw [mul_zero,Real.exp_zero,sub_self]
  unfold budget
  norm_num
  positivity

/- Exercise both time alignments with actual source weights at D=4, P=2, N=4. -/
example {L M m : ℕ} [NeZero L] [NeZero M] [NeZero m] {ε β J s : ℝ}
    (h : Extended 4 4 2 ε J β s) (hm : m = ⌊β / duration ε J⌋₊) (hM : m ≤ M)
    (g : (Cubical.torus (ZMod 4) 4 L).cell (0+1+1) → ZMod 4 → ℂ)
    (hg : ∀ c, ∑ j, ‖g c j‖ ≤ s)
    (S : Finset (Spacetime.Col (Cubical.torus (ZMod 4) 4 L) (0+1) M))
    (hc : ∀ x ∈ S, (Spacetime.product (Cubical.torus (ZMod 4) 4 L) M).boundary 0 x = 0)
    (hconn : ∀ x ∈ S, ((Cubical.primalGrid (ZMod 4) 4 L).fineContact
      (Cubical.TimeBlocks.balanced M m hM) false (0+1)).Connected x)
    (r : Cubical.Site 4 L (0+1) m) (n : ℕ) (hn : 1 ≤ n)
    (ho : ∀ x ∈ S, r ∈ occupied (Cubical.primalGrid (ZMod 4) 4 L) hM false x ∧
        (occupied (Cubical.primalGrid (ZMod 4) 4 L) hM false x).card = n) :
    (∑ x ∈ S, ‖fineWeight (X := Cubical.torus (ZMod 4) 4 L) (p := 0)
      (fun c _ => electric (Vpar (↑(β/M : ℝ)) (g c))) false (fun _ => β/M) (fun _ => J) x‖) ≤
      (3 * Real.exp 1 * 6^4) ^ (n-1) * (4 * ε) ^ n := by
  have ht := equal_steps h.duration_pos h.cold hm hM
  have he := rooted_activity (Cubical.primalGrid (ZMod 4) 4 L) false (p := 0)
    (fun _ => J) (fun c _ => electric (Vpar (↑(β/M : ℝ)) (g c)))
    (fun q => Function.bijective_id) h (by decide)
    ht ht (fun _ => le_rfl) (fun c => (slice_weights ht h.source h.slice_small 1 (g c) (hg c)).1)
    S hc hconn r n hn ho
  simpa only [Nat.cast_ofNat] using he

example {L M m : ℕ} [NeZero L] [NeZero M] [NeZero m] {ε β J s : ℝ}
    (h : Extended 4 4 2 ε J β s) (hm : m = ⌊β / duration ε J⌋₊) (hM : m ≤ M)
    (g : (Cubical.dualGrid (ZMod 4) 4 L).cell (0+1+1) → ZMod 4 → ℂ)
    (hg : ∀ c, ∑ j, ‖g c j‖ ≤ s)
    (S : Finset (Spacetime.Col (Cubical.dualGrid (ZMod 4) 4 L) (0+1) M))
    (hc : ∀ x ∈ S, (Spacetime.product (Cubical.dualGrid (ZMod 4) 4 L) M).boundary 0 x = 0)
    (hconn : ∀ x ∈ S, ((Cubical.orientedGrid (ZMod 4) 4 L).fineContact
      (Cubical.TimeBlocks.balanced M m hM) true (0+1)).Connected x)
    (r : Cubical.Site 4 L (0+1) m) (n : ℕ) (hn : 1 ≤ n)
    (ho : ∀ x ∈ S, r ∈ occupied (Cubical.orientedGrid (ZMod 4) 4 L) hM true x ∧
        (occupied (Cubical.orientedGrid (ZMod 4) 4 L) hM true x).card = n) :
    (∑ x ∈ S, ‖fineWeight (X := Cubical.dualGrid (ZMod 4) 4 L) (p := 0)
      (fun c _ => magnetic (Wperp 1 (↑(β/M : ℝ)) (g c))) true (fun _ => β/M) (fun _ => J) x‖) ≤
      (3 * Real.exp 1 * 6^4) ^ (n-1) * (4 * ε) ^ n := by
  have ht := equal_steps h.duration_pos h.cold hm hM
  have he := rooted_activity (Cubical.orientedGrid (ZMod 4) 4 L) true (p := 0)
    (fun _ => J) (fun c _ => magnetic (Wperp 1 (↑(β/M : ℝ)) (g c)))
    (fun q => (Cubical.gridCell (ZMod 4) 4 L q).symm.bijective) h (by decide)
    ht ht (fun _ => le_rfl) (fun c => (slice_weights ht h.source h.slice_small 1 (g c) (hg c)).2)
    S hc hconn r n hn ho
  simpa only [Nat.cast_ofNat] using he

end
