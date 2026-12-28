import PolymerGas

open PolymerGas PolymerGas.Pressure
open scoped Classical
noncomputable section

#check PolymerGas.Pressure.Mode
#check PolymerGas.Pressure.SiteModes
#check PolymerGas.Pressure.Sources
#check PolymerGas.Pressure.TailBound
#check PolymerGas.Pressure.clockSource
#check PolymerGas.Pressure.finiteTrace
#check PolymerGas.Pressure.pack
#check PolymerGas.Pressure.readMode
#check PolymerGas.Pressure.shiftSource
#check PolymerGas.Pressure.squareDensity
#check PolymerGas.Pressure.stepMatrix

#check PolymerGas.Pressure.amplitude_continuous
#print PolymerGas.Pressure.amplitude_continuous
#print axioms PolymerGas.Pressure.amplitude_continuous

#check PolymerGas.Pressure.cluster_continuous
#print PolymerGas.Pressure.cluster_continuous
#print axioms PolymerGas.Pressure.cluster_continuous

#check PolymerGas.Pressure.coefficient_bound
#print PolymerGas.Pressure.coefficient_bound
#print axioms PolymerGas.Pressure.coefficient_bound

#check PolymerGas.Pressure.diff_product
#print PolymerGas.Pressure.diff_product
#print axioms PolymerGas.Pressure.diff_product

#check PolymerGas.Pressure.edge_continuous
#print PolymerGas.Pressure.edge_continuous
#print axioms PolymerGas.Pressure.edge_continuous

#check PolymerGas.Pressure.eventually_square_analytic
#print PolymerGas.Pressure.eventually_square_analytic
#print axioms PolymerGas.Pressure.eventually_square_analytic

#check PolymerGas.Pressure.finite_trace_entire
#print PolymerGas.Pressure.finite_trace_entire
#print axioms PolymerGas.Pressure.finite_trace_entire

#check PolymerGas.Pressure.horizontal_diff
#print PolymerGas.Pressure.horizontal_diff
#print axioms PolymerGas.Pressure.horizontal_diff

#check PolymerGas.Pressure.label_cost_floor
#print PolymerGas.Pressure.label_cost_floor
#print axioms PolymerGas.Pressure.label_cost_floor

#check PolymerGas.Pressure.log_lift_at
#print PolymerGas.Pressure.log_lift_at
#print axioms PolymerGas.Pressure.log_lift_at

#check PolymerGas.Pressure.log_lift_on
#print PolymerGas.Pressure.log_lift_on
#print axioms PolymerGas.Pressure.log_lift_on

#check PolymerGas.Pressure.norm_le_iff
#print PolymerGas.Pressure.norm_le_iff
#print axioms PolymerGas.Pressure.norm_le_iff

#check PolymerGas.Pressure.norm_lt_iff
#print PolymerGas.Pressure.norm_lt_iff
#print axioms PolymerGas.Pressure.norm_lt_iff

#check PolymerGas.Pressure.pack_read
#print PolymerGas.Pressure.pack_read
#print axioms PolymerGas.Pressure.pack_read

#check PolymerGas.Pressure.power_diff
#print PolymerGas.Pressure.power_diff
#print axioms PolymerGas.Pressure.power_diff

#check PolymerGas.Pressure.read_pack
#print PolymerGas.Pressure.read_pack
#print axioms PolymerGas.Pressure.read_pack

#check PolymerGas.Pressure.read_zero
#print PolymerGas.Pressure.read_zero
#print axioms PolymerGas.Pressure.read_zero

#check PolymerGas.Pressure.site_norm
#print PolymerGas.Pressure.site_norm
#print axioms PolymerGas.Pressure.site_norm

#check PolymerGas.Pressure.source_clock
#print PolymerGas.Pressure.source_clock
#print axioms PolymerGas.Pressure.source_clock

#check PolymerGas.Pressure.source_mode
#print PolymerGas.Pressure.source_mode
#print axioms PolymerGas.Pressure.source_mode

#check PolymerGas.Pressure.source_polynomial
#print PolymerGas.Pressure.source_polynomial
#print axioms PolymerGas.Pressure.source_polynomial

#check PolymerGas.Pressure.source_shift
#print PolymerGas.Pressure.source_shift
#print axioms PolymerGas.Pressure.source_shift

#check PolymerGas.Pressure.square_activity_continuous
#print PolymerGas.Pressure.square_activity_continuous
#print axioms PolymerGas.Pressure.square_activity_continuous

#check PolymerGas.Pressure.square_continuous
#print PolymerGas.Pressure.square_continuous
#print axioms PolymerGas.Pressure.square_continuous

#check PolymerGas.Pressure.square_holomorphic
#print PolymerGas.Pressure.square_holomorphic
#print axioms PolymerGas.Pressure.square_holomorphic

#check PolymerGas.Pressure.square_room
#print PolymerGas.Pressure.square_room
#print axioms PolymerGas.Pressure.square_room

#check PolymerGas.Pressure.step_diff
#print PolymerGas.Pressure.step_diff
#print axioms PolymerGas.Pressure.step_diff

#check PolymerGas.Pressure.vertical_diff
#print PolymerGas.Pressure.vertical_diff
#print axioms PolymerGas.Pressure.vertical_diff

open Point Cubical Quantum Filter

example (s : Sources 4 Unit) : pack (shiftSource s) (clockSource s) = s := pack_read s

example (g h : Unit → ZMod 4 → ℂ) (hg : g () 0 = 0) (hh : h () 0 = 0) :
    shiftSource (pack g h) = g ∧ clockSource (pack g h) = h :=
  read_pack g h (fun _ => hg) (fun _ => hh)

example (s : Sources 1 Unit) : ‖s‖ ≤ 0 := by
  apply (Pressure.norm_le_iff s le_rfl).mpr
  intro i
  have he : Finset.univ.erase (0 : ZMod 1) = ∅ := by
    ext x
    simp [Subsingleton.elim x 0]
  rw [he,Finset.sum_empty]

example (s : Sources 4 Empty) {r : ℝ} (hr : 0 < r) : ‖s‖ < r :=
  (Pressure.norm_lt_iff s hr).mpr (fun i => Empty.elim i)

example (s : Sources 4 Unit) :
    shiftSource s () 0 = 0 ∧ clockSource s () 0 = 0 :=
  ⟨read_zero Sum.inl s (), read_zero Sum.inr s ()⟩

example (s : Sources 4 Unit) (r : ℝ) (hr : 0 < r) :
    ‖s‖ < r ↔ ∑ j ∈ Finset.univ.erase (0 : ZMod 4),
      (‖shiftSource s () j‖ + ‖clockSource s () j‖) < r := by
  rw [Pressure.norm_lt_iff s hr]
  exact ⟨fun h => h (), fun h _ => h⟩

example (X : Cellular (ZMod 4)) (p : ℕ) (τ : ℂ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ) :
    Differentiable ℂ (finiteTrace X p τ J K 0) ∧ Differentiable ℂ (finiteTrace X p τ J K 1) :=
  ⟨finite_trace_entire X p τ J K 0, finite_trace_entire X p τ J K 1⟩

-- The value of F lies on the principal cut.
example (x : ℂ) : DifferentiableAt ℂ (fun _ : ℂ => (Real.pi : ℂ) * Complex.I) x := by
  refine log_lift_at (F := fun _ => -1) (v := 1) one_ne_zero
    (differentiableAt_const _) continuousAt_const ?_
  exact Eventually.of_forall (fun _ => by simp [Complex.exp_pi_mul_I])

example {β B : ℝ} (hb : 0 < β)
    (h : SquareRegion 4 squareDegree (ratio 4 β B) (Real.exp (β*0)-1)) :
    ∃ r : ℝ, 0 < r ∧ SquareRegion 4 squareDegree (ratio 4 β B) (Real.exp (β*r)-1) :=
  square_room hb le_rfl h

-- The first Trotter number and a common neighborhood for every allowed J,K.
example {β B : ℝ} (hb : 0 < β) (hB : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
    (J : Vtx 2 L → ℝ) (K : Tile 2 L → ℝ)
    (_ : ∀ a, 0 ≤ J a) (_ : ∀ a, J a ≤ B) (_ : ∀ c, 0 ≤ K c) (_ : ∀ c, K c ≤ B),
    DifferentiableOn ℂ (squareDensity (N := 4) β J K 1) (Metric.ball 0 r) := by
  obtain ⟨ε,hε,he⟩ := square_interval 4 square_degree_pos hb hB
  obtain ⟨r,hr,ha⟩ := eventually_square_analytic hb hB.le le_rfl (he 0 le_rfl hε)
  refine ⟨r,hr,?_⟩
  filter_upwards [ha] with L hl
  intro _ J K hj hjb hk hkb
  exact (hl 1 J K hj hjb hk hkb).1

end
