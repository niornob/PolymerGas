import PolymerGas.Pressure.PeriodicSource
import PolymerGas.Pressure.PressureLimit
import PolymerGas.Pressure.QuantumAnalytic

namespace PolymerGas.Pressure
open Filter Topology Metric Quantum Cubical
open scoped Classical
noncomputable section

variable {N d p q : ℕ} [NeZero N] [NeZero q]
variable (J : Cell d q p → ℝ) (K : Cell d q ((p : ℤ)+1+1) → ℝ)

def cellQuantum (β : ℝ) (i : ℕ) [NeZero i] (x : CellSources N d p q) :=
  quantumFamily (torus (ZMod N) d (q*i)) p β (fun a => J (periodCell q a))
    (fun c => K (periodCell q c)) (pullSources (periodCell q) x)

variable {i : ℕ} [NeZero i] {R C β : ℝ}

theorem cell_holomorphic {M : ℕ} {P : CellSources N d p q → ℂ}
    (h : MeshBound (closedBall 0 R) 0 ((↑(q*i) : ℝ)^d) C (cellTrace J K β i M) P) :
    DifferentiableOn ℂ P (ball 0 R) := by
  have he : Differentiable ℂ (cellTrace (N := N) J K β i M) :=
    (finite_trace_entire (torus (ZMod N) d (q*i)) p (↑(β/M : ℝ))
      (fun a => J (periodCell q a)) (fun c => K (periodCell q c)) M).comp
      (pullSources (periodCell q) : CellSources N d p q →L[ℂ] CellSources N d p (q*i)).differentiable
  have hv : 0 < (↑(q*i) : ℝ)^d := pow_pos (by exact_mod_cast NeZero.pos (q*i)) _
  exact log_lift_on (by exact_mod_cast hv.ne') isOpen_ball he
    (h.1.mono ball_subset_closedBall) (fun x hx => (h.2.2 x (ball_subset_closedBall hx)).1)

theorem cell_mesh {P : ℕ → CellSources N d p q → ℂ} (hr : 0 ≤ R)
    (h : ∀ᶠ M in atTop, MeshBound (closedBall 0 R) 0 ((↑(q*i) : ℝ)^d) C
      (cellTrace J K β i M) (P M)) :
    QuantumPressure ((↑(q*i) : ℝ)^d) C R (cellQuantum J K β i) P := by
  let X := torus (ZMod N) d (q*i)
  let A : X.cell p → ℂ := fun a => J (periodCell q a)
  let B : X.cell ((p:ℤ)+1+1) → ℂ := fun c => K (periodCell q c)
  let T : CellSources N d p q →L[ℂ] CellSources N d p (q*i) := pullSources (periodCell q)
  have hv : 1 ≤ (↑(q*i) : ℝ) := by exact_mod_cast NeZero.pos (q*i)
  refine pressure_limit (one_le_pow₀ hv) hr
    ((quantum_trace_entire X p β A B).comp T.differentiable) ?_ h
  apply ((closed_trace_limit X p β A B hr).comp T).mono
  intro x hx
  change T x ∈ closedBall 0 R
  rw [mem_closedBall,dist_zero_right] at hx ⊢
  exact (pull_norm _ x).trans hx

theorem cell_quantum_branch {r m : ℕ} [NeZero m] (hd : p+1+(r+1) = d)
    (hb : 0 ≤ β) {P : ℕ → CellSources N d p q → ℂ}
    (h : ∀ M ≥ m, MeshBound (closedBall 0 R) 0 ((↑(q*i) : ℝ)^d) C
      (cellTrace J K β i M) (P M))
    (x : CellSources N d p q) (hx : reflect x = x) (hr : x ∈ closedBall 0 R) :
    infinitePressure P x = ↑(spatialQuantum (periodicData (cellData J K x hx)) β i) := by
  rw [spatialQuantum,dif_neg (NeZero.ne i)]
  have he := (Complex.continuous_ofReal.tendsto _).comp
    (real_mesh_limit (periodicData (cellData J K x hx) i) hd hb)
  apply Tendsto.limUnder_eq
  apply he.congr'
  filter_upwards [eventually_ge_atTop m] with M hm
  letI : NeZero M := ⟨((NeZero.pos m).trans_le hm).ne'⟩
  have ht := cell_branch J K hd hb (h M hm) x hx hr
  rw [spatialPressure,dif_neg (NeZero.ne i)] at ht
  exact ht.symm

end
end PolymerGas.Pressure
