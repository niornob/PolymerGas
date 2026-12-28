import PolymerGas.Pressure.ComplexLimits
import PolymerGas.Pressure.PeriodicMesh

namespace PolymerGas.Pressure
open Filter Topology Metric Quantum Cubical
open scoped Classical
noncomputable section

variable {N d p q : ℕ} [NeZero N] [NeZero q]
variable (J : Cell d q p → ℝ) (K : Cell d q ((p : ℤ)+1+1) → ℝ)

variable {m : ℕ} [NeZero m] {R C β : ℝ} {P : ℕ → ℕ → CellSources N d p q → ℂ}

def CellBounds (β R C : ℝ) (m : ℕ) (P : ℕ → ℕ → CellSources N d p q → ℂ) : Prop :=
  ∀ᶠ i in atTop, ∀ [NeZero i], ∀ M ≥ m,
    MeshBound (closedBall 0 R) 0 ((↑(q*i) : ℝ)^d) C (cellTrace J K β i M) (P i M)

theorem cell_cauchy {r : ℕ} (hd : p+1+(r+1) = d) (hb : 0 ≤ β)
    (h : CellBounds J K β R C m P) (x : CellSources N d p q)
    (hr : x ∈ ball 0 R) (hx : reflect x = x) :
    UniformCauchySeqOn (fun i M => P i M x) atTop (Set.Ici m) := by
  have hC : 0 ≤ max ‖J‖ ‖K‖ := (norm_nonneg _).trans (le_max_left _ _)
  have hj (a) : |J a| ≤ max ‖J‖ ‖K‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm J a).trans (le_max_left _ _)
  have hk (c) : |K c| ≤ max ‖J‖ ‖K‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm K c).trans (le_max_right _ _)
  have ht := cell_bound J K hj hk x hx (by simpa using (ball_subset_closedBall hr) : ‖x‖ ≤ R)
  obtain ⟨_,_,_,_,hu,_⟩ := periodic_hermitian_limits _ hd hb hC
    (nonempty_ball.mp ⟨x,hr⟩).le ht
  obtain ⟨k,hk'⟩ := eventually_atTop.1 h
  have he (i : ℕ) (hi : max 1 k ≤ i) (M : ℕ) (hm : M ≥ m) :
      P i M x = ↑(spatialPressure (periodicData (cellData J K x hx)) β i M) := by
    letI : NeZero i := ⟨(show 0 < i from (max_le_iff.mp hi).1).ne'⟩
    letI : NeZero M := ⟨((NeZero.pos m).trans_le hm).ne'⟩
    exact cell_branch J K hd hb (hk' i (max_le_iff.mp hi).2 M hm) x hx (ball_subset_closedBall hr)
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨l,hl⟩ := Metric.uniformCauchySeqOn_iff.mp hu.uniformCauchySeqOn ε hε
  refine ⟨max (max 1 k) l,fun i hi j hj M hm => ?_⟩
  rw [he i (max_le_iff.mp hi).1 M hm,he j (max_le_iff.mp hj).1 M hm]
  simpa [dist_eq_norm_sub,← Complex.ofReal_sub] using hl i (max_le_iff.mp hi).2 j
    (max_le_iff.mp hj).2 M (show 1 ≤ M from (NeZero.pos m).trans_le hm)

theorem periodic_complex_limits {r : ℕ} (hd : p+1+(r+1) = d) (hb : 0 ≤ β) (hr : 0 ≤ R)
    (h : CellBounds J K β R C m P) :
    ∃ Z W, ComplexLimits P (fun i => infinitePressure (P i)) W Z m R := by
  letI : FiniteDimensional ℝ (CellSources N d p q) := by
    unfold CellSources Sources SiteModes
    infer_instance
  refine complex_limits (C := C) source_slice ?_ (cell_cauchy J K hd hb h) ?_
  · filter_upwards [h,eventually_gt_atTop 0] with i hi hi'
    letI : NeZero i := ⟨hi'.ne'⟩
    intro M hm
    exact ⟨cell_holomorphic J K (hi M hm),fun x hx =>
      ((hi M hm).2.2 x (ball_subset_closedBall hx)).2⟩
  · filter_upwards [h,eventually_gt_atTop 0] with i hi hi'
    letI : NeZero i := ⟨hi'.ne'⟩
    exact (cell_mesh J K hr (eventually_atTop.2 ⟨m,hi⟩)).1.mono ball_subset_closedBall

end
end PolymerGas.Pressure
