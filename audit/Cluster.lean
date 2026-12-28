import PolymerGas

open PolymerGas.Cluster
open scoped Classical

#check PolymerGas.Cluster.mass
#check PolymerGas.Cluster.value
#check PolymerGas.Cluster.Absolute
#check PolymerGas.Cluster.component
#check PolymerGas.Cluster.partitionCoeff
#check PolymerGas.Cluster.logCoeff
#check PolymerGas.Cluster.Forest
#check PolymerGas.Cluster.before
#check PolymerGas.Cluster.keep
#check PolymerGas.Cluster.expPart
#check PolymerGas.Cluster.edges
#check PolymerGas.Cluster.Linked
#check PolymerGas.Cluster.Spans
#check PolymerGas.Cluster.connected
#check PolymerGas.Cluster.edgeWeight
#check PolymerGas.Cluster.phi
#check PolymerGas.Cluster.factor
#check PolymerGas.Cluster.height
#check PolymerGas.Cluster.trees
#check PolymerGas.Cluster.optional
#check PolymerGas.Cluster.allWeight
#check PolymerGas.Cluster.connectedWeight
#check PolymerGas.Cluster.allSum
#check PolymerGas.Cluster.connectedSum
#check PolymerGas.Cluster.restrictLabels
#check PolymerGas.Cluster.KP
#check PolymerGas.Cluster.branch
#check PolymerGas.Cluster.heightLimit
#check PolymerGas.Cluster.tilted
#check PolymerGas.Cluster.markedTerm
#check PolymerGas.Cluster.Marked
#check PolymerGas.Cluster.tailTerm
#check PolymerGas.Cluster.partition
#check PolymerGas.Cluster.clusterLog
#check PolymerGas.Cluster.liftEdge
#check PolymerGas.Cluster.rootTerm
#check PolymerGas.Cluster.HeightBound
#check PolymerGas.Cluster.partitionSeries
#check PolymerGas.Cluster.logSeries

#check PolymerGas.Cluster.abs_mul
#print PolymerGas.Cluster.abs_mul
#print axioms PolymerGas.Cluster.abs_mul

#check PolymerGas.Cluster.value_mul
#print PolymerGas.Cluster.value_mul
#print axioms PolymerGas.Cluster.value_mul

#check PolymerGas.Cluster.mass_mul
#print PolymerGas.Cluster.mass_mul
#print axioms PolymerGas.Cluster.mass_mul

#check PolymerGas.Cluster.abs_power
#print PolymerGas.Cluster.abs_power
#print axioms PolymerGas.Cluster.abs_power

#check PolymerGas.Cluster.exp_double_summable
#print PolymerGas.Cluster.exp_double_summable
#print axioms PolymerGas.Cluster.exp_double_summable

#check PolymerGas.Cluster.branch_count
#print PolymerGas.Cluster.branch_count
#print axioms PolymerGas.Cluster.branch_count

#check PolymerGas.Cluster.root_zero
#print PolymerGas.Cluster.root_zero
#print axioms PolymerGas.Cluster.root_zero

#check PolymerGas.Cluster.component_mem
#print PolymerGas.Cluster.component_mem
#print axioms PolymerGas.Cluster.component_mem

#check PolymerGas.Cluster.component_split
#print PolymerGas.Cluster.component_split
#print axioms PolymerGas.Cluster.component_split

#check PolymerGas.Cluster.join_component
#print PolymerGas.Cluster.join_component
#print axioms PolymerGas.Cluster.join_component

#check PolymerGas.Cluster.disjoint_side
#print PolymerGas.Cluster.disjoint_side
#print axioms PolymerGas.Cluster.disjoint_side

#check PolymerGas.Cluster.sum_by_root
#print PolymerGas.Cluster.sum_by_root
#print axioms PolymerGas.Cluster.sum_by_root

#check PolymerGas.Cluster.labelled_recurrence
#print PolymerGas.Cluster.labelled_recurrence
#print axioms PolymerGas.Cluster.labelled_recurrence

#check PolymerGas.Cluster.coeff_recurrence
#print PolymerGas.Cluster.coeff_recurrence
#print axioms PolymerGas.Cluster.coeff_recurrence

#check PolymerGas.Cluster.forest_insert
#print PolymerGas.Cluster.forest_insert
#print axioms PolymerGas.Cluster.forest_insert

#check PolymerGas.Cluster.keep_sub
#print PolymerGas.Cluster.keep_sub
#print axioms PolymerGas.Cluster.keep_sub

#check PolymerGas.Cluster.keep_link
#print PolymerGas.Cluster.keep_link
#print axioms PolymerGas.Cluster.keep_link

#check PolymerGas.Cluster.keep_spans
#print PolymerGas.Cluster.keep_spans
#print axioms PolymerGas.Cluster.keep_spans

#check PolymerGas.Cluster.keep_eq
#print PolymerGas.Cluster.keep_eq
#print axioms PolymerGas.Cluster.keep_eq

#check PolymerGas.Cluster.keep_forest
#print PolymerGas.Cluster.keep_forest
#print axioms PolymerGas.Cluster.keep_forest

#check PolymerGas.Cluster.expPart_const
#print PolymerGas.Cluster.expPart_const
#print axioms PolymerGas.Cluster.expPart_const

#check PolymerGas.Cluster.expPart_derivative
#print PolymerGas.Cluster.expPart_derivative
#print axioms PolymerGas.Cluster.expPart_derivative

#check PolymerGas.Cluster.formal_exp_coeff
#print PolymerGas.Cluster.formal_exp_coeff
#print axioms PolymerGas.Cluster.formal_exp_coeff

#check PolymerGas.Cluster.link_edge
#print PolymerGas.Cluster.link_edge
#print axioms PolymerGas.Cluster.link_edge

#check PolymerGas.Cluster.link_mono
#print PolymerGas.Cluster.link_mono
#print axioms PolymerGas.Cluster.link_mono

#check PolymerGas.Cluster.spans_mono
#print PolymerGas.Cluster.spans_mono
#print axioms PolymerGas.Cluster.spans_mono

#check PolymerGas.Cluster.mem_edges
#print PolymerGas.Cluster.mem_edges
#print axioms PolymerGas.Cluster.mem_edges

#check PolymerGas.Cluster.mem_connected
#print PolymerGas.Cluster.mem_connected
#print axioms PolymerGas.Cluster.mem_connected

#check PolymerGas.Cluster.expand_graphs
#print PolymerGas.Cluster.expand_graphs
#print axioms PolymerGas.Cluster.expand_graphs

#check PolymerGas.Cluster.factor_pairs
#print PolymerGas.Cluster.factor_pairs
#print axioms PolymerGas.Cluster.factor_pairs

#check PolymerGas.Cluster.repeat_zero
#print PolymerGas.Cluster.repeat_zero
#print axioms PolymerGas.Cluster.repeat_zero

#check PolymerGas.Cluster.phi_singleton
#print PolymerGas.Cluster.phi_singleton
#print axioms PolymerGas.Cluster.phi_singleton

#check PolymerGas.Cluster.mixed_factor
#print PolymerGas.Cluster.mixed_factor
#print axioms PolymerGas.Cluster.mixed_factor

#check PolymerGas.Cluster.height_bound
#print PolymerGas.Cluster.height_bound
#print axioms PolymerGas.Cluster.height_bound

#check PolymerGas.Cluster.height_mono
#print PolymerGas.Cluster.height_mono
#print axioms PolymerGas.Cluster.height_mono

#check PolymerGas.Cluster.interval_sum
#print PolymerGas.Cluster.interval_sum
#print axioms PolymerGas.Cluster.interval_sum

#check PolymerGas.Cluster.mem_trees
#print PolymerGas.Cluster.mem_trees
#print axioms PolymerGas.Cluster.mem_trees

#check PolymerGas.Cluster.optional_disjoint
#print PolymerGas.Cluster.optional_disjoint
#print axioms PolymerGas.Cluster.optional_disjoint

#check PolymerGas.Cluster.keep_tree
#print PolymerGas.Cluster.keep_tree
#print axioms PolymerGas.Cluster.keep_tree

#check PolymerGas.Cluster.keep_fiber
#print PolymerGas.Cluster.keep_fiber
#print axioms PolymerGas.Cluster.keep_fiber

#check PolymerGas.Cluster.allSum_zero
#print PolymerGas.Cluster.allSum_zero
#print axioms PolymerGas.Cluster.allSum_zero

#check PolymerGas.Cluster.connectedSum_zero
#print PolymerGas.Cluster.connectedSum_zero
#print axioms PolymerGas.Cluster.connectedSum_zero

#check PolymerGas.Cluster.allSum_cutoff
#print PolymerGas.Cluster.allSum_cutoff
#print axioms PolymerGas.Cluster.allSum_cutoff

#check PolymerGas.Cluster.restrict_bijective
#print PolymerGas.Cluster.restrict_bijective
#print axioms PolymerGas.Cluster.restrict_bijective

#check PolymerGas.Cluster.sum_split
#print PolymerGas.Cluster.sum_split
#print axioms PolymerGas.Cluster.sum_split

#check PolymerGas.Cluster.branch_nonneg
#print PolymerGas.Cluster.branch_nonneg
#print axioms PolymerGas.Cluster.branch_nonneg

#check PolymerGas.Cluster.kp_height
#print PolymerGas.Cluster.kp_height
#print axioms PolymerGas.Cluster.kp_height

#check PolymerGas.Cluster.kp_limit
#print PolymerGas.Cluster.kp_limit
#print axioms PolymerGas.Cluster.kp_limit

#check PolymerGas.Cluster.tilted_product
#print PolymerGas.Cluster.tilted_product
#print axioms PolymerGas.Cluster.tilted_product

#check PolymerGas.Cluster.marked_total
#print PolymerGas.Cluster.marked_total
#print axioms PolymerGas.Cluster.marked_total

#check PolymerGas.Cluster.tail_majorized
#print PolymerGas.Cluster.tail_majorized
#print axioms PolymerGas.Cluster.tail_majorized

#check PolymerGas.Cluster.marked_converges
#print PolymerGas.Cluster.marked_converges
#print axioms PolymerGas.Cluster.marked_converges

#check PolymerGas.Cluster.cluster_tail
#print PolymerGas.Cluster.cluster_tail
#print axioms PolymerGas.Cluster.cluster_tail

#check PolymerGas.Cluster.marked_log
#print PolymerGas.Cluster.marked_log
#print axioms PolymerGas.Cluster.marked_log

#check PolymerGas.Cluster.mixed_symm
#print PolymerGas.Cluster.mixed_symm
#print axioms PolymerGas.Cluster.mixed_symm

#check PolymerGas.Cluster.mixed_diag
#print PolymerGas.Cluster.mixed_diag
#print axioms PolymerGas.Cluster.mixed_diag

#check PolymerGas.Cluster.mixed_bound
#print PolymerGas.Cluster.mixed_bound
#print axioms PolymerGas.Cluster.mixed_bound

#check PolymerGas.Cluster.partition_finite
#print PolymerGas.Cluster.partition_finite
#print axioms PolymerGas.Cluster.partition_finite

#check PolymerGas.Cluster.exp_clusterLog
#print PolymerGas.Cluster.exp_clusterLog
#print axioms PolymerGas.Cluster.exp_clusterLog

#check PolymerGas.Cluster.partition_ne_zero
#print PolymerGas.Cluster.partition_ne_zero
#print axioms PolymerGas.Cluster.partition_ne_zero

#check PolymerGas.Cluster.component_sum
#print PolymerGas.Cluster.component_sum
#print axioms PolymerGas.Cluster.component_sum

#check PolymerGas.Cluster.root_recurrence
#print PolymerGas.Cluster.root_recurrence
#print axioms PolymerGas.Cluster.root_recurrence

#check PolymerGas.Cluster.edges_map
#print PolymerGas.Cluster.edges_map
#print axioms PolymerGas.Cluster.edges_map

#check PolymerGas.Cluster.spans_map
#print PolymerGas.Cluster.spans_map
#print axioms PolymerGas.Cluster.spans_map

#check PolymerGas.Cluster.factor_map
#print PolymerGas.Cluster.factor_map
#print axioms PolymerGas.Cluster.factor_map

#check PolymerGas.Cluster.phi_map
#print PolymerGas.Cluster.phi_map
#print axioms PolymerGas.Cluster.phi_map

#check PolymerGas.Cluster.marked_tree
#print PolymerGas.Cluster.marked_tree
#print axioms PolymerGas.Cluster.marked_tree

#check PolymerGas.Cluster.marked_of_height
#print PolymerGas.Cluster.marked_of_height
#print axioms PolymerGas.Cluster.marked_of_height

#check PolymerGas.Cluster.expansion_of_height
#print PolymerGas.Cluster.expansion_of_height
#print axioms PolymerGas.Cluster.expansion_of_height

#check PolymerGas.Cluster.series_derivative
#print PolymerGas.Cluster.series_derivative
#print axioms PolymerGas.Cluster.series_derivative

#check PolymerGas.Cluster.exponential_formula
#print PolymerGas.Cluster.exponential_formula
#print axioms PolymerGas.Cluster.exponential_formula

#check PolymerGas.Cluster.phi_two
#print PolymerGas.Cluster.phi_two
#print axioms PolymerGas.Cluster.phi_two

#check PolymerGas.Cluster.phi_three
#print PolymerGas.Cluster.phi_three
#print axioms PolymerGas.Cluster.phi_three

#check PolymerGas.Cluster.tree_sum
#print PolymerGas.Cluster.tree_sum
#print axioms PolymerGas.Cluster.tree_sum

#check PolymerGas.Cluster.cluster_tree
#print PolymerGas.Cluster.cluster_tree
#print axioms PolymerGas.Cluster.cluster_tree

#check PolymerGas.Cluster.mixed_partition
#print PolymerGas.Cluster.mixed_partition
#print axioms PolymerGas.Cluster.mixed_partition

#check PolymerGas.Cluster.mixed_families
#print PolymerGas.Cluster.mixed_families
#print axioms PolymerGas.Cluster.mixed_families

/- Empty set, a repeated label, and the formal coefficients of log (1 + z). -/

private def hard (_ _ : Unit) : ℂ := -1

example : factor hard (fun _ : Fin 0 => ()) Finset.univ = 1 := by
  simp [factor, edges]

example : phi hard (fun _ : Fin 0 => ()) Finset.univ = 0 := by
  simp [phi]

example : phi hard (fun _ : Fin 1 => ()) Finset.univ = 1 := by
  simpa using phi_singleton hard (fun _ : Fin 1 => ()) 0

example : factor hard (fun _ : Fin 2 => ()) Finset.univ = 0 := by
  apply repeat_zero hard (fun _ => rfl)
  exact fun h => (by decide : (0 : Fin 2) ≠ 1) (h (by simp) (by simp) rfl)

example : phi hard (fun _ : Fin 2 => ()) Finset.univ = -1 := by
  exact phi_two hard _

example : phi hard (fun _ : Fin 3 => ()) Finset.univ = 2 := by
  rw [phi_three]
  norm_num [hard]

example (z : ℂ) : partition hard (fun _ => z) = 1 + z := by
  rw [partition_finite _ _ (fun _ => rfl)]
  simp [partitionCoeff, allSum, allWeight, factor_pairs, Finset.filter_singleton, Finset.sum_range_succ]

example (z : ℂ) : logCoeff hard (fun _ => z) 2 = -(z ^ 2) / 2 := by
  simp [logCoeff, connectedSum, connectedWeight, phi_two, hard, Nat.factorial]
  ring

example (z : ℂ) : logCoeff hard (fun _ => z) 3 = z ^ 3 / 3 := by
  simp [logCoeff, connectedSum, connectedWeight, phi_three, hard, Nat.factorial]
  ring

/- A triangle with equal keys would retain all three edges. -/
example : keep (fun _ => 0) (edges (Finset.univ : Finset (Fin 3))) = edges Finset.univ := by
  refine Finset.Subset.antisymm (keep_sub _ _) ?_
  intro e he
  refine Finset.mem_filter.mpr ⟨he, fun hl => ?_⟩
  have hn := (mem_edges.mp he).2.2.ne
  have h := hl (fun i => decide (i = e.1)) (by simp [before])
  simp [hn.symm] at h

example {E : Type} [DecidableEq E] (w : E → ℂ) (t : Finset E) :
    (∑ g ∈ t.powerset with t ⊆ g, ∏ e ∈ g, w e) = ∏ e ∈ t, w e := by
  simpa using interval_sum w t ∅ (by simp)

example (j : ℕ) (x : Unit) : height (fun _ _ : Unit => 0) j x = 1 := by
  cases j <;> simp [height]

example : (((∑ i ∈ (∅ : Finset ℕ), (i + 1)).factorial : ℝ)⁻¹ *
    Nat.multinomial (∅ : Finset ℕ) (fun i => i + 1)) * (∏ i ∈ (∅ : Finset ℕ), ((i : ℝ) + 1)) = 1 := by
  exact (branch_count (∅ : Finset ℕ) (fun i => i)).trans Finset.prod_empty

example (z : Unit → ℂ) (a : Unit → ℝ) : rootTerm hard z a () 0 = 1 :=
  root_zero _ _ _ _

/- The two edges through 0 are scanned first. The last edge is redundant. -/
example : (1,2) ∉ keep (fun e : Fin 3 × Fin 3 => e.1.val * 3 + e.2.val)
    (edges Finset.univ) := by
  intro h
  apply (Finset.mem_filter.mp h).2
  intro c hc
  exact (hc (0,1) (by decide)).symm.trans (hc (0,2) (by decide))

/- At zero activity the only positive rooted weight is the singleton.
This checks that the remaining counting premise holds in the degenerate case. -/
example {P : Type} [Fintype P] (ζ : P → P → ℂ) (a : P → ℝ) :
    HeightBound ζ (fun _ => 0) a := by
  intro x s
  refine ⟨0, ?_⟩
  have hz (n : ℕ) (hn : n ≠ 0) : rootTerm ζ (fun _ => 0) a x n = 0 := by
    cases n with
    | zero => contradiction
    | succ n => simp [rootTerm]
  by_cases h : 0 ∈ s
  · rw [Finset.sum_eq_single_of_mem 0 h (fun n _ hn => hz n hn), root_zero, height]
  · rw [Finset.sum_eq_zero (fun n hn => hz n (by rintro rfl; contradiction)), height]
    exact zero_le_one
