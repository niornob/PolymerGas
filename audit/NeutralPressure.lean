import PolymerGas

open PolymerGas PolymerGas.Pressure
open scoped Classical
noncomputable section

#check PolymerGas.Pressure.AbsoluteLog
#print PolymerGas.Pressure.AbsoluteLog
#check PolymerGas.Pressure.LogSeries
#print PolymerGas.Pressure.LogSeries
#check PolymerGas.Pressure.LogSeries.pull
#print PolymerGas.Pressure.LogSeries.pull
#check PolymerGas.Pressure.LogSeries.term
#print PolymerGas.Pressure.LogSeries.term
#check PolymerGas.Pressure.NeutralPressure
#print PolymerGas.Pressure.NeutralPressure
#check PolymerGas.Pressure.PeriodicLimit
#print PolymerGas.Pressure.PeriodicLimit
#check PolymerGas.Pressure.PointRegion
#print PolymerGas.Pressure.PointRegion
#check PolymerGas.Pressure.PressureFamily
#print PolymerGas.Pressure.PressureFamily
#check PolymerGas.Pressure.PressureFamily.finite
#print PolymerGas.Pressure.PressureFamily.finite
#check PolymerGas.Pressure.RegularPressure
#print PolymerGas.Pressure.RegularPressure
#check PolymerGas.Pressure.Stability
#print PolymerGas.Pressure.Stability
#check PolymerGas.Pressure.StableVolumes
#print PolymerGas.Pressure.StableVolumes
#check PolymerGas.Pressure.Suppression
#print PolymerGas.Pressure.Suppression
#check PolymerGas.Pressure.Thermodynamic
#print PolymerGas.Pressure.Thermodynamic
#check PolymerGas.Pressure.extendedFamily
#print PolymerGas.Pressure.extendedFamily
#check PolymerGas.Pressure.extendedSeries
#print PolymerGas.Pressure.extendedSeries
#check PolymerGas.Pressure.logMajorant
#print PolymerGas.Pressure.logMajorant
#check PolymerGas.Pressure.magneticFamily
#print PolymerGas.Pressure.magneticFamily
#check PolymerGas.Pressure.magneticSeries
#print PolymerGas.Pressure.magneticSeries
#check PolymerGas.Pressure.pointFamily
#print PolymerGas.Pressure.pointFamily
#check PolymerGas.Pressure.pointSeries
#print PolymerGas.Pressure.pointSeries
#check PolymerGas.Pressure.squareFamily
#print PolymerGas.Pressure.squareFamily
#check PolymerGas.Pressure.squareSeries
#print PolymerGas.Pressure.squareSeries
#check PolymerGas.Pressure.tupleMass
#print PolymerGas.Pressure.tupleMass

#check PolymerGas.Pressure.AbsoluteLog.normalized
#print PolymerGas.Pressure.AbsoluteLog.normalized
#print axioms PolymerGas.Pressure.AbsoluteLog.normalized

#check PolymerGas.Pressure.AbsoluteLog.pull
#print PolymerGas.Pressure.AbsoluteLog.pull
#print axioms PolymerGas.Pressure.AbsoluteLog.pull

#check PolymerGas.Pressure.MeshBound.regular
#print PolymerGas.Pressure.MeshBound.regular
#print axioms PolymerGas.Pressure.MeshBound.regular

#check PolymerGas.Pressure.StableVolumes.periodic
#print PolymerGas.Pressure.StableVolumes.periodic
#print axioms PolymerGas.Pressure.StableVolumes.periodic

#check PolymerGas.Pressure.Thermodynamic.majorant
#print PolymerGas.Pressure.Thermodynamic.majorant
#print axioms PolymerGas.Pressure.Thermodynamic.majorant

#check PolymerGas.Pressure.VolumeBounds.shrink
#print PolymerGas.Pressure.VolumeBounds.shrink
#print axioms PolymerGas.Pressure.VolumeBounds.shrink

#check PolymerGas.Pressure.absolute_log
#print PolymerGas.Pressure.absolute_log
#print axioms PolymerGas.Pressure.absolute_log

#check PolymerGas.Pressure.assemble_pressure
#print PolymerGas.Pressure.assemble_pressure
#print axioms PolymerGas.Pressure.assemble_pressure

#check PolymerGas.Pressure.extended_series
#print PolymerGas.Pressure.extended_series
#print axioms PolymerGas.Pressure.extended_series

#check PolymerGas.Pressure.extended_stability
#print PolymerGas.Pressure.extended_stability
#print axioms PolymerGas.Pressure.extended_stability

#check PolymerGas.Pressure.extended_suppression
#print PolymerGas.Pressure.extended_suppression
#print axioms PolymerGas.Pressure.extended_suppression

#check PolymerGas.Pressure.floor_ready
#print PolymerGas.Pressure.floor_ready
#print axioms PolymerGas.Pressure.floor_ready

#check PolymerGas.Pressure.join_series
#print PolymerGas.Pressure.join_series
#print axioms PolymerGas.Pressure.join_series

#check PolymerGas.Pressure.log_term_geometric
#print PolymerGas.Pressure.log_term_geometric
#print axioms PolymerGas.Pressure.log_term_geometric

#check PolymerGas.Pressure.low_activity_region
#print PolymerGas.Pressure.low_activity_region
#print axioms PolymerGas.Pressure.low_activity_region

#check PolymerGas.Pressure.magnetic_series_eventually
#print PolymerGas.Pressure.magnetic_series_eventually
#print axioms PolymerGas.Pressure.magnetic_series_eventually

#check PolymerGas.Pressure.magnetic_stability
#print PolymerGas.Pressure.magnetic_stability
#print axioms PolymerGas.Pressure.magnetic_stability

#check PolymerGas.Pressure.majorant_summable
#print PolymerGas.Pressure.majorant_summable
#print axioms PolymerGas.Pressure.majorant_summable

#check PolymerGas.Pressure.mass_bound
#print PolymerGas.Pressure.mass_bound
#print axioms PolymerGas.Pressure.mass_bound

#check PolymerGas.Pressure.mirror_closed
#print PolymerGas.Pressure.mirror_closed
#print axioms PolymerGas.Pressure.mirror_closed

#check PolymerGas.Pressure.point_series
#print PolymerGas.Pressure.point_series
#print axioms PolymerGas.Pressure.point_series

#check PolymerGas.Pressure.point_series_eventually
#print PolymerGas.Pressure.point_series_eventually
#print axioms PolymerGas.Pressure.point_series_eventually

#check PolymerGas.Pressure.point_stability
#print PolymerGas.Pressure.point_stability
#print axioms PolymerGas.Pressure.point_stability

#check PolymerGas.Pressure.point_total_mass
#print PolymerGas.Pressure.point_total_mass
#print axioms PolymerGas.Pressure.point_total_mass

#check PolymerGas.Pressure.point_volume_mass
#print PolymerGas.Pressure.point_volume_mass
#print axioms PolymerGas.Pressure.point_volume_mass

#check PolymerGas.Pressure.square_series
#print PolymerGas.Pressure.square_series
#print axioms PolymerGas.Pressure.square_series

#check PolymerGas.Pressure.square_series_eventually
#print PolymerGas.Pressure.square_series_eventually
#print axioms PolymerGas.Pressure.square_series_eventually

#check PolymerGas.Pressure.square_stability
#print PolymerGas.Pressure.square_stability
#print axioms PolymerGas.Pressure.square_stability

#check PolymerGas.Pressure.tuple_dominates
#print PolymerGas.Pressure.tuple_dominates
#print axioms PolymerGas.Pressure.tuple_dominates

#check PolymerGas.Pressure.volume_stability
#print PolymerGas.Pressure.volume_stability
#print axioms PolymerGas.Pressure.volume_stability

open Point Cubical Quantum Filter Topology Activity Cluster Metric

#print PolymerGas.Activity.Bounds
#print PolymerGas.Cluster.tailTerm
#print PolymerGas.Cluster.markedTerm
#print PolymerGas.Pressure.PeriodicConvergence

-- A zero source radius does not force the real branch or the trace to be trivial.
example : MeshBound (closedBall (0:ℂ) 0) 0 1 1 (fun _ => Complex.exp 1) (fun _ => 1) ∧
    Complex.exp 1 ≠ 1 := by
  refine ⟨⟨continuousOn_const,rfl,fun _ _ => by simp⟩,?_⟩
  have h : Real.exp 1 ≠ 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  simpa using (show (↑(Real.exp 1) : ℂ) ≠ ↑(1:ℝ) from by exact_mod_cast h)

example : ∀ x ∈ closedBall (0:ℂ) 0,
    Complex.exp 1 ≠ 0 ∧ Real.exp (-(1 * 1)) ≤ ‖Complex.exp 1‖ := by
  have h : MeshBound (closedBall (0:ℂ) 0) 0 1 1 (fun _ => Complex.exp 1) (fun _ => 1) :=
    ⟨continuousOn_const,rfl,fun _ _ => by simp⟩
  exact (h.regular le_rfl (differentiable_const _)).2

example (R : ℂ) : logTerm R 0 = R := by simp [logTerm]
example (R : ℂ) : logTerm R 1 = -(R^2) / 2 := by norm_num [logTerm]
example (n : ℕ) : logTerm 0 n = 0 := by simp [logTerm]
example : logTerm (-1/2) 1 = -1/8 := by norm_num [logTerm]
example : HasSum (logTerm (-1/2)) (Complex.log (1 + (-1/2))) :=
  (large_log (R := -1/2) (by norm_num)).1
example (n : ℕ) : ‖logTerm (-1/2) n‖ ≤ (1/2:ℝ)^n :=
  log_term_geometric (by norm_num) n

example : HasSum (Sum.elim (fun _ : ℕ => (0:ℂ)) (fun _ : ℕ => (0:ℂ))) (0+0) :=
  (join_series hasSum_zero hasSum_zero hasSum_zero.summable.norm hasSum_zero.summable.norm).1

example {I : Type} [Fintype I] (K : I → I → ℂ) (z : I → ℂ) : tupleMass K z 0 = 0 := by
  simp [tupleMass,connectedWeight,phi]

example (K : Empty → Empty → ℂ) (z : Empty → ℂ) (n : ℕ) : tupleMass K z (n+1) = 0 := by
  haveI : IsEmpty (Fin (n+1) → Empty) := ⟨fun f => (f 0).elim⟩
  simp [tupleMass]

example (B δ : ℝ) : logMajorant δ B (.inl 0) = B := by simp [logMajorant]
example (B δ : ℝ) : logMajorant δ B (.inr 0) = 1 := by simp [logMajorant]
example : Summable (logMajorant 1 0) := majorant_summable zero_lt_one _

section
variable {N : ℕ} [NeZero N] {β A B s ε : ℝ}

example {I : Type} [Fintype I] (K : I → I → ℂ) (z : I → ℂ) (a : I → ℝ)
    (h : Activity.Bounds K z a 4 1 1) :
    ∑' n, tailTerm K z a 0 n ≤ 32 := by
  have ht := (h.2.2.2.2.2 0).2
  norm_num at ht
  exact ht

example (ha : 0 < A) (hB : 0 < B) :
    ∀ᶠ β : ℝ in atTop, PointRegion N 3 β A B 0 := by
  filter_upwards [lattice_cold_region N (D := 3) le_rfl ha hB] with β h
  obtain ⟨r,hr,h⟩ := h
  exact ⟨(h 0 le_rfl hr).static.2,(h 0 le_rfl hr).source.2⟩

example : ∃ ε : ℝ, Extended 2 4 2 ε 1 (duration ε 1) 0 := by
  have ht : 0 < Activity.threshold 4 := by unfold Activity.threshold; positivity
  refine ⟨Activity.threshold 4 / 2, ⟨by decide,by decide⟩, zero_lt_one, le_rfl,
    ?_,le_rfl,?_⟩
  · push_cast
    constructor <;> linarith
  · rw [mul_zero,Real.exp_zero,sub_self]
    unfold budget
    push_cast
    positivity

-- Both endpoint dimensions and the minimal extended dimension.
example (hb : 0 < β) (hB : 0 < B) :
    Thermodynamic (squareFamily (N := N) β B) β 0 := by
  have hq := ratio_strict (N := N) hb hB
  apply (low_activity_region N hb hB (le_refl 0)).square
  simpa using (square_positive N square_degree_pos hq.1 hq.2).2.2

example (hb : 0 < β) (hB : 0 < B) (ha : 0 < A) (hs : 0 ≤ s)
    (h : PointRegion N 3 β A B s) :
    Thermodynamic (pointFamily (N := N) (D := 3) β A B B) β s :=
  ((low_activity_region N hb hB hs).endpoints 3 A le_rfl ha h).1

example (hb : 0 < β) (hB : 0 < B) (ha : 0 < A) (hs : 0 ≤ s)
    (h : PointRegion N 3 β A B s) :
    Thermodynamic (magneticFamily (N := N) (p := 1) (D := 3) rfl β A B B) β s :=
  ((low_activity_region N hb hB hs).endpoints 3 A le_rfl ha h).2 1 rfl

example (h : Extended N 4 2 ε A β s) : 0 < ⌊β / duration ε A⌋₊ ∧ 0 < β :=
  ⟨(floor_ready (k := 0) h).1,(floor_ready (k := 0) h).2.1⟩

example (h : Extended N 4 2 ε A (duration ε A) s) :
    Suppression N 4 0 1 (duration ε A) A s := by
  apply extended_suppression h
  rw [div_self h.duration_pos.ne',Nat.floor_one]

example (h : Extended N 4 2 ε A β s) :
    let m := ⌊β / duration ε A⌋₊
    letI : NeZero m := ⟨(floor_ready (k := 0) h).1.ne'⟩
    Thermodynamic (extendedFamily (N := N) (D := 4) (k := 0) (m := m) β A A) β s :=
  ((low_activity_region N (floor_ready (k := 0) h).2.1 h.coupling h.source).extended
    4 0 ε A h le_rfl).1

example (h : Thermodynamic (squareFamily (N := N) β B) β s) :
    ∃ R : ℝ, s < R ∧ PeriodicLimit (squareFamily (N := N) β B) R := by
  obtain ⟨R,_,_,_,hr,_,_,hp⟩ := h
  exact ⟨R,hr,hp⟩

end
end
