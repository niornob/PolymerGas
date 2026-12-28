import PolymerGas
import Mathlib.Analysis.Complex.ExponentialBounds

open PolymerGas.Cluster
open scoped Classical
noncomputable section

#check PolymerGas.Cluster.logMass
#check PolymerGas.Cluster.rootMajor
#check PolymerGas.Cluster.assignments
#check PolymerGas.Cluster.site
#check PolymerGas.Cluster.rooted
#check PolymerGas.Cluster.total
#check PolymerGas.Cluster.glue
#check PolymerGas.Cluster.changeCost
#check PolymerGas.Cluster.logTerm
#check PolymerGas.Cluster.arc
#check PolymerGas.Cluster.change
#check PolymerGas.Cluster.delta
#check PolymerGas.Cluster.projected
#check PolymerGas.Cluster.relative
#check PolymerGas.Cluster.remainder
#check PolymerGas.Cluster.remainderMass
#check PolymerGas.Cluster.allowance
#check PolymerGas.Cluster.absoluteRatio
#check PolymerGas.Cluster.dressed
#check PolymerGas.Cluster.treeCoeff
#check PolymerGas.Cluster.limb
#check PolymerGas.Cluster.splitCost
#check PolymerGas.Cluster.treeSeries
#check PolymerGas.Cluster.limbSeries
#check PolymerGas.Cluster.treeSum

#check PolymerGas.Cluster.absolute_log
#print PolymerGas.Cluster.absolute_log
#print axioms PolymerGas.Cluster.absolute_log

#check PolymerGas.Cluster.rootMajor_nonneg
#print PolymerGas.Cluster.rootMajor_nonneg
#print axioms PolymerGas.Cluster.rootMajor_nonneg

#check PolymerGas.Cluster.rootMajor_bound
#print PolymerGas.Cluster.rootMajor_bound
#print axioms PolymerGas.Cluster.rootMajor_bound

#check PolymerGas.Cluster.any_root
#print PolymerGas.Cluster.any_root
#print axioms PolymerGas.Cluster.any_root

#check PolymerGas.Cluster.assign_root
#print PolymerGas.Cluster.assign_root
#print axioms PolymerGas.Cluster.assign_root

#check PolymerGas.Cluster.site_nonneg
#print PolymerGas.Cluster.site_nonneg
#print axioms PolymerGas.Cluster.site_nonneg

#check PolymerGas.Cluster.rooted_nonneg
#print PolymerGas.Cluster.rooted_nonneg
#print axioms PolymerGas.Cluster.rooted_nonneg

#check PolymerGas.Cluster.total_nonneg
#print PolymerGas.Cluster.total_nonneg
#print axioms PolymerGas.Cluster.total_nonneg

#check PolymerGas.Cluster.rooted_congr
#print PolymerGas.Cluster.rooted_congr
#print axioms PolymerGas.Cluster.rooted_congr

#check PolymerGas.Cluster.sum_branches
#print PolymerGas.Cluster.sum_branches
#print axioms PolymerGas.Cluster.sum_branches

#check PolymerGas.Cluster.delta_bound
#print PolymerGas.Cluster.delta_bound
#print axioms PolymerGas.Cluster.delta_bound

#check PolymerGas.Cluster.absolute_change
#print PolymerGas.Cluster.absolute_change
#print axioms PolymerGas.Cluster.absolute_change

#check PolymerGas.Cluster.log_delta
#print PolymerGas.Cluster.log_delta
#print axioms PolymerGas.Cluster.log_delta

#check PolymerGas.Cluster.quantum_change
#print PolymerGas.Cluster.quantum_change
#print axioms PolymerGas.Cluster.quantum_change

#check PolymerGas.Cluster.partial_mul_le
#print PolymerGas.Cluster.partial_mul_le
#print axioms PolymerGas.Cluster.partial_mul_le

#check PolymerGas.Cluster.large_log
#print PolymerGas.Cluster.large_log
#print axioms PolymerGas.Cluster.large_log

#check PolymerGas.Cluster.arc_color
#print PolymerGas.Cluster.arc_color
#print axioms PolymerGas.Cluster.arc_color

#check PolymerGas.Cluster.arc_out
#print PolymerGas.Cluster.arc_out
#print axioms PolymerGas.Cluster.arc_out

#check PolymerGas.Cluster.forest_sub
#print PolymerGas.Cluster.forest_sub
#print axioms PolymerGas.Cluster.forest_sub

#check PolymerGas.Cluster.detach
#print PolymerGas.Cluster.detach
#print axioms PolymerGas.Cluster.detach

#check PolymerGas.Cluster.height_bound_trees
#print PolymerGas.Cluster.height_bound_trees
#print axioms PolymerGas.Cluster.height_bound_trees

#check PolymerGas.Cluster.general_marked
#print PolymerGas.Cluster.general_marked
#print axioms PolymerGas.Cluster.general_marked

#check PolymerGas.Cluster.kp_expansion
#print PolymerGas.Cluster.kp_expansion
#print axioms PolymerGas.Cluster.kp_expansion

#check PolymerGas.Cluster.family_event
#print PolymerGas.Cluster.family_event
#print axioms PolymerGas.Cluster.family_event

#check PolymerGas.Cluster.correction_mass
#print PolymerGas.Cluster.correction_mass
#print axioms PolymerGas.Cluster.correction_mass

#check PolymerGas.Cluster.mixed_kp
#print PolymerGas.Cluster.mixed_kp
#print axioms PolymerGas.Cluster.mixed_kp

#check PolymerGas.Cluster.multiplier_change
#print PolymerGas.Cluster.multiplier_change
#print axioms PolymerGas.Cluster.multiplier_change

#check PolymerGas.Cluster.kp_nonneg
#print PolymerGas.Cluster.kp_nonneg
#print axioms PolymerGas.Cluster.kp_nonneg

#check PolymerGas.Cluster.kp_change
#print PolymerGas.Cluster.kp_change
#print axioms PolymerGas.Cluster.kp_change

#check PolymerGas.Cluster.weight_change
#print PolymerGas.Cluster.weight_change
#print axioms PolymerGas.Cluster.weight_change

#check PolymerGas.Cluster.delta_nonneg
#print PolymerGas.Cluster.delta_nonneg
#print axioms PolymerGas.Cluster.delta_nonneg

#check PolymerGas.Cluster.delta_coeff
#print PolymerGas.Cluster.delta_coeff
#print axioms PolymerGas.Cluster.delta_coeff

#check PolymerGas.Cluster.normalize_count
#print PolymerGas.Cluster.normalize_count
#print axioms PolymerGas.Cluster.normalize_count

#check PolymerGas.Cluster.power_nonneg
#print PolymerGas.Cluster.power_nonneg
#print axioms PolymerGas.Cluster.power_nonneg

#check PolymerGas.Cluster.partial_pow_le
#print PolymerGas.Cluster.partial_pow_le
#print axioms PolymerGas.Cluster.partial_pow_le

#check PolymerGas.Cluster.partial_exp_le
#print PolymerGas.Cluster.partial_exp_le
#print axioms PolymerGas.Cluster.partial_exp_le

#check PolymerGas.Cluster.nonempty_families
#print PolymerGas.Cluster.nonempty_families
#print axioms PolymerGas.Cluster.nonempty_families

#check PolymerGas.Cluster.projection_identity
#print PolymerGas.Cluster.projection_identity
#print axioms PolymerGas.Cluster.projection_identity

#check PolymerGas.Cluster.projection_bound
#print PolymerGas.Cluster.projection_bound
#print axioms PolymerGas.Cluster.projection_bound

#check PolymerGas.Cluster.quantum_projection
#print PolymerGas.Cluster.quantum_projection
#print axioms PolymerGas.Cluster.quantum_projection

#check PolymerGas.Cluster.absoluteRatio_series
#print PolymerGas.Cluster.absoluteRatio_series
#print axioms PolymerGas.Cluster.absoluteRatio_series

#check PolymerGas.Cluster.ratio_exp
#print PolymerGas.Cluster.ratio_exp
#print axioms PolymerGas.Cluster.ratio_exp

#check PolymerGas.Cluster.ratio_absolute
#print PolymerGas.Cluster.ratio_absolute
#print axioms PolymerGas.Cluster.ratio_absolute

#check PolymerGas.Cluster.fixed_large_family
#print PolymerGas.Cluster.fixed_large_family
#print axioms PolymerGas.Cluster.fixed_large_family

#check PolymerGas.Cluster.marked_count
#print PolymerGas.Cluster.marked_count
#print axioms PolymerGas.Cluster.marked_count

#check PolymerGas.Cluster.treeCoeff_succ
#print PolymerGas.Cluster.treeCoeff_succ
#print axioms PolymerGas.Cluster.treeCoeff_succ

#check PolymerGas.Cluster.treeCoeff_nonneg
#print PolymerGas.Cluster.treeCoeff_nonneg
#print axioms PolymerGas.Cluster.treeCoeff_nonneg

#check PolymerGas.Cluster.limb_nonneg
#print PolymerGas.Cluster.limb_nonneg
#print axioms PolymerGas.Cluster.limb_nonneg

#check PolymerGas.Cluster.splitCost_sum
#print PolymerGas.Cluster.splitCost_sum
#print axioms PolymerGas.Cluster.splitCost_sum

#check PolymerGas.Cluster.total_bound
#print PolymerGas.Cluster.total_bound
#print axioms PolymerGas.Cluster.total_bound

#check PolymerGas.Cluster.root_le_coeff
#print PolymerGas.Cluster.root_le_coeff
#print axioms PolymerGas.Cluster.root_le_coeff

#check PolymerGas.Cluster.limb_succ
#print PolymerGas.Cluster.limb_succ
#print axioms PolymerGas.Cluster.limb_succ

#check PolymerGas.Cluster.tree_derivative
#print PolymerGas.Cluster.tree_derivative
#print axioms PolymerGas.Cluster.tree_derivative

#check PolymerGas.Cluster.tree_exp
#print PolymerGas.Cluster.tree_exp
#print axioms PolymerGas.Cluster.tree_exp

#check PolymerGas.Cluster.partial_tree
#print PolymerGas.Cluster.partial_tree
#print axioms PolymerGas.Cluster.partial_tree

#check PolymerGas.Cluster.cover_sum
#print PolymerGas.Cluster.cover_sum
#print axioms PolymerGas.Cluster.cover_sum

#check PolymerGas.Cluster.tree_nonneg
#print PolymerGas.Cluster.tree_nonneg
#print axioms PolymerGas.Cluster.tree_nonneg

#check PolymerGas.Cluster.tree_split
#print PolymerGas.Cluster.tree_split
#print axioms PolymerGas.Cluster.tree_split

#check PolymerGas.Cluster.site_split
#print PolymerGas.Cluster.site_split
#print axioms PolymerGas.Cluster.site_split

#check PolymerGas.Cluster.rooted_split
#print PolymerGas.Cluster.rooted_split
#print axioms PolymerGas.Cluster.rooted_split

#check PolymerGas.Cluster.total_split
#print PolymerGas.Cluster.total_split
#print axioms PolymerGas.Cluster.total_split

#check PolymerGas.Cluster.total_single
#print PolymerGas.Cluster.total_single
#print axioms PolymerGas.Cluster.total_single

#check PolymerGas.Cluster.root_as_total
#print PolymerGas.Cluster.root_as_total
#print axioms PolymerGas.Cluster.root_as_total

/- Numerical checks of the majorant recurrence, independent of any use of Cayley's formula. -/
private def unitK (_ _ : Unit) : ℝ := 1

private theorem t0 : treeCoeff unitK 0 () = 1 := by rw [treeCoeff]
private theorem t1 : treeCoeff unitK 1 () = 1 := by
  rw [treeCoeff_succ]
  norm_num [Finset.sum_range_succ,limb,unitK,t0]

private theorem t2 : treeCoeff unitK 2 () = 3/2 := by
  rw [treeCoeff_succ]
  norm_num [Finset.sum_range_succ,limb,unitK,t0,t1]

private theorem t3 : treeCoeff unitK 3 () = 8/3 := by
  rw [treeCoeff_succ]
  norm_num [Finset.sum_range_succ,limb,unitK,t0,t1,t2]

example : treeCoeff unitK 4 () = 125/24 := by
  rw [treeCoeff_succ]
  norm_num [Finset.sum_range_succ,limb,unitK,t0,t1,t2,t3]

example (k : ℝ) : treeCoeff (fun _ _ : Unit => k) 2 () = 3 * k^2 / 2 := by
  let K := fun _ _ : Unit => k
  have h0 : treeCoeff K 0 () = 1 := by rw [treeCoeff]
  have h1 : treeCoeff K 1 () = k := by
    rw [treeCoeff_succ]
    simp [limb, h0, K]
  change treeCoeff K 2 () = _
  rw [treeCoeff_succ]
  norm_num [limb, Finset.sum_range_succ, K, h0, h1]
  ring

example (F G : PowerSeries ℝ) (hf : ∀ i, 0 ≤ PowerSeries.coeff i F)
    (hg : ∀ i, 0 ≤ PowerSeries.coeff i G) :
    PowerSeries.coeff 0 (F * G) ≤ PowerSeries.coeff 0 F * PowerSeries.coeff 0 G := by
  simpa only [Nat.zero_add, Finset.sum_range_one] using partial_mul_le F G hf hg 0

/- A repeated label with nonzero activity, a zero multiplier, and a complex phase. -/
private def hard (_ _ : Unit) : ℂ := -1
private def activity (_ : Unit) : ℂ := 1/10
private def size (_ : Unit) : ℝ := 1/2
private theorem disk (x y : Unit) : ‖1 + hard x y‖ ≤ 1 := by simp [hard]
private theorem small : KP hard activity size := by
  intro x
  norm_num [hard, activity, size, norm_div]
  linarith [Real.exp_one_lt_three]

example : Summable (markedTerm hard activity size ()) ∧
    ∑' n, markedTerm hard activity size () n ≤ ‖activity ()‖ * Real.exp (2 * size ()) :=
  general_marked _ _ _ (fun _ _ => rfl) disk small ()

example : Complex.exp (clusterLog hard activity) = 1 + 1/10 := by
  rw [(kp_expansion _ _ _ (fun _ _ => rfl) disk small).2.2.1,partition_finite _ _ (fun _ => rfl)]
  simp [partitionCoeff, allSum, allWeight, factor_pairs, Finset.filter_singleton,
    Finset.sum_range_succ, activity]

example : ‖clusterLog hard (change activity (fun _ => 0)) - clusterLog hard activity‖ ≤
    changeCost activity size (fun _ => 0) :=
  quantum_change _ _ _ _ (fun _ _ => rfl) disk small (by simp)

private def phasePair (x y : Bool) : ℂ := if x = y then -1 else Complex.I - 1

example : partition phasePair (fun _ => 1/100) ≠ 0 := by
  have hs : ∀ x y, phasePair x y = phasePair y x := by
    intro x y
    simp [phasePair,eq_comm]
  have hb : ∀ x y, ‖1 + phasePair x y‖ ≤ 1 := by
    intro x y
    unfold phasePair
    split <;> simp
  have hk : KP phasePair (fun _ => 1/100) (fun _ => 1/2) := by
    intro x
    have hu (y : Bool) : ‖phasePair x y‖ ≤ 2 := by
      unfold phasePair
      split
      · norm_num
      · exact (norm_sub_le _ _).trans (by norm_num)
    refine le_trans (Finset.sum_le_sum (s := Finset.univ)
      (g := fun _ => 2 * ‖(1/100 : ℂ)‖ * Real.exp (2 * (1/2))) fun y _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu y)
          (norm_nonneg _)) (Real.exp_pos _).le) ?_
    norm_num [norm_div]
    linarith [Real.exp_one_lt_three]
  exact (kp_expansion _ _ _ hs hb hk).2.2.2.1

example : ‖Complex.log (1 + (-1/2 : ℂ))‖ ≤ 2 * ‖(-1/2 : ℂ)‖ :=
  (large_log (R := -1/2) (by norm_num [norm_div])).2.2.1

/- A genuinely nonempty large family. Its weight is imaginary and its multiplier is one. -/
private def ampl (s : Finset Unit) : ℂ := if s = ∅ then 1 else Complex.I / 4
private def oneW (_ : Finset Unit) (_ : Unit) : ℂ := 1

example : projected hard activity {()} ampl oneW ≠ 0 := by
  have hc (t : Finset Unit) (ht : t ∈ ({()} : Finset Unit).powerset.erase ∅) :
      ‖ampl t‖ ≤ ∏ _i ∈ t, (1/4 : ℝ) := by
    have h : t = {()} := by
      obtain ⟨hn,hs⟩ := Finset.mem_erase.mp ht
      ext i
      obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      cases j
      cases i
      simp [hj]
    rw [h]
    norm_num [ampl,norm_div]
  have hs : allowance {()} (fun _ => 1/4) (fun _ => 0) ≤ 1/2 := by
    simp [allowance,dressed]
    have h := Real.exp_bound_div_one_sub_of_interval (x := 1/4) (by norm_num) (by norm_num)
    linarith
  have h := quantum_projection hard activity size {()} (fun _ => 1/4) (fun _ => 0) ampl oneW
    (fun _ _ => rfl) disk small (by intros; norm_num) hc (by simp [oneW])
    (by simp [changeCost,oneW]) (by simp [ampl]) (by simp [oneW]) hs
  exact h.2.2.2.2.2.2.2

end
