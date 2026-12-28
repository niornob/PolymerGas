import PolymerGas.Pressure.ClosedTrace
import PolymerGas.Pressure.PressureLimit
import PolymerGas.Pressure.SourceOrigin

/-! The volume is fixed throughout the mesh limit. Values below the starting mesh
are defined as zero and have no effect on convergence. -/

namespace PolymerGas.Pressure
open Filter Topology Metric
open scoped Classical
noncomputable section

def meshes {E : Type} (m : ℕ) [NeZero m]
    (P : ∀ M : ℕ, [NeZero M] → m ≤ M → E → ℂ) (M : ℕ) : E → ℂ :=
  if h : m ≤ M then
    letI : NeZero M := ⟨((NeZero.pos m).trans_le h).ne'⟩
    P M h
  else 0

theorem meshes_apply {E : Type} {m M : ℕ} [NeZero m] [NeZero M]
    (P : ∀ M : ℕ, [NeZero M] → m ≤ M → E → ℂ) (h : m ≤ M) :
    meshes m P M = P M h := dif_pos h

def VolumeBounds {E : Type} [NormedAddCommGroup E] (v C R : ℝ) (m : ℕ)
    (F P : ℕ → E → ℂ) : Prop :=
  ∀ M ≥ m, MeshBound (closedBall 0 R) 0 v C (F M) (P M)

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p : ℕ) (β : ℝ)
    (J : X.cell p → ℂ) (K : X.cell (p+1+1) → ℂ)

theorem volume_bounds {m L D : ℕ} [NeZero L] [NeZero m] {r R C : ℝ} (hr : 0 ≤ r) (hR : r < R)
    (P : ∀ M : ℕ, [NeZero M] → m ≤ M → Sources N (X.cell (p+1)) → ℂ)
    (ha : ∀ (M : ℕ) [NeZero M] (h : m ≤ M), DifferentiableOn ℂ (P M h) (Metric.ball 0 R))
    (h0 : ∀ (M : ℕ) [NeZero M] (h : m ≤ M), (P M h 0).im = 0)
    (hb : ∀ (M : ℕ) [NeZero M] (h : m ≤ M) (t : Sources N (X.cell (p+1))),
      (∀ i, ∑ j ∈ Finset.univ.erase (0 : ZMod N), (‖shiftSource t i j‖ + ‖clockSource t i j‖) ≤ r) →
      Complex.exp ((L:ℂ)^D * P M h t) = trotterFamily X p β J K M t ∧ ‖P M h t‖ ≤ C) :
    VolumeBounds ((L:ℝ)^D) C r m (trotterFamily X p β J K) (meshes m P) := by
  intro M hm
  letI : NeZero M := ⟨((NeZero.pos m).trans_le hm).ne'⟩
  rw [meshes_apply P hm]
  refine ⟨(ha M hm).continuousOn.mono (Metric.closedBall_subset_ball hR),h0 M hm,?_⟩
  intro t ht
  rw [Complex.ofReal_pow,Complex.ofReal_natCast]
  exact hb M hm t ((norm_le_iff t hr).mp (by simpa using ht))

theorem VolumeBounds.quantum {m L D : ℕ} [NeZero L] {r C : ℝ} (hr : 0 ≤ r)
    {P : ℕ → Sources N (X.cell (p+1)) → ℂ}
    (h : VolumeBounds ((L:ℝ)^D) C r m (trotterFamily X p β J K) P) :
    QuantumPressure ((L:ℝ)^D) C r (quantumFamily X p β J K) P := by
  have hv : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  exact pressure_limit (one_le_pow₀ hv) hr (quantum_trace_entire X p β J K)
    (closed_trace_limit X p β J K hr) (eventually_atTop.2 ⟨m,h⟩)

end
end PolymerGas.Pressure
