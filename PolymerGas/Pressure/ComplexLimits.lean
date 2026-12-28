import PolymerGas.Pressure.UniformJoint
import PolymerGas.Pressure.Vitali

namespace PolymerGas.Pressure
open Filter Topology Metric
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R r C : ℝ}

variable {P : ℕ → ℕ → E → ℂ} {Q W : ℕ → E → ℂ} {Z : E → ℂ} {m : ℕ}

/-- The two iterated limits agree with the joint one, locally uniformly.
All the spatial limits above the mesh cutoff are holomorphic as well. -/
structure ComplexLimits (P : ℕ → ℕ → E → ℂ) (Q W : ℕ → E → ℂ)
    (Z : E → ℂ) (m : ℕ) (R : ℝ) : Prop where
  joint : ∀ r < R, UniformJoint P Q W Z m (closedBall 0 r)
  holomorphic : DifferentiableOn ℂ Z (ball 0 R)
  fixedMesh : ∀ M ≥ m, DifferentiableOn ℂ (W M) (ball 0 R)

theorem interior_eventually {F : ℕ → E → ℂ} {g : E → ℂ}
    (hd : ∀ᶠ i in atTop, DifferentiableOn ℂ (F i) (ball 0 R))
    (hu : ∀ r < R, TendstoUniformlyOn F g atTop (closedBall 0 r)) :
    DifferentiableOn ℂ g (ball 0 R) := by
  intro x hx
  obtain ⟨r,hxr,hr⟩ := exists_between (mem_ball.mp hx)
  obtain ⟨k,hk⟩ := eventually_atTop.1 hd
  have ht : Tendsto (fun n : ℕ => k + n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id
  have hu' : TendstoUniformlyOn (fun n => F (k+n)) g atTop (ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => ht.eventually (Metric.tendstoUniformlyOn_iff.mp
      ((hu r hr).mono ball_subset_closedBall) ε hε)
  exact ((interior_limit (fun n => (hk (k+n) (Nat.le_add_right k n)).mono (ball_subset_ball hr.le))
    hu').differentiableAt (isOpen_ball.mem_nhds (mem_ball.mpr hxr))).differentiableWithinAt

theorem complex_limits [ProperSpace E] {H : E → Prop} (hs : RealSlice H)
    (hp : ∀ᶠ i in atTop, ∀ M ∈ Set.Ici m, DifferentiableOn ℂ (P i M) (ball 0 R) ∧
      ∀ x ∈ ball 0 R, ‖P i M x‖ ≤ C)
    (hu : ∀ x ∈ ball 0 R, H x →
      UniformCauchySeqOn (fun i M => P i M x) atTop (Set.Ici m))
    (hq : ∀ᶠ i in atTop, TendstoUniformlyOn (P i) (Q i) atTop (ball 0 R)) :
    ∃ Z W, ComplexLimits P Q W Z m R := by
  let Z (x : E) := limUnder atTop (fun i => Q i x)
  let W (M : ℕ) (x : E) := limUnder atTop (fun i => P i M x)
  have hj (r : ℝ) (hr : r < R) : UniformJoint P Q W Z m (closedBall 0 r) := by
    have hc := slice_cauchy hs hr hp hu
    have hs' := closedBall_subset_ball (x := (0 : E)) hr
    apply uniform_joint hc (hq.mono (fun _ h => h.mono hs'))
    · intro x hx
      have hc' : UniformCauchySeqOn (fun i M => P i M x) atTop (Set.Ici m) := by
        rw [Metric.uniformCauchySeqOn_iff]
        intro ε hε
        obtain ⟨l,hl⟩ := Metric.uniformCauchySeqOn_iff.mp hc ε hε
        exact ⟨l,fun i hi j hj M hM => hl _ hi _ hj (M,x) ⟨hM,hx⟩⟩
      obtain ⟨z,_,_,hz,_⟩ := joint_limits (Q := fun i => Q i x) hc'
        (hq.mono (fun _ h => h.tendsto_at (hs' hx)))
      unfold Z
      rwa [hz.limUnder_eq]
    · intro x hx M hM
      obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq (x := (M,x)) ⟨hM,hx⟩)
      change Tendsto (fun i => P i M x) atTop (𝓝 w) at hw
      unfold W
      rwa [hw.limUnder_eq]
  refine ⟨Z,W,hj,?_,?_⟩
  · apply interior_eventually _ (fun r hr => (hj r hr).quantum)
    filter_upwards [hp,hq] with i hi hiq
    exact interior_eventually ((eventually_ge_atTop m).mono (fun M hm => (hi M hm).1))
      (fun r hr => hiq.mono (closedBall_subset_ball hr))
  · intro M hm
    apply interior_eventually (hp.mono (fun _ hi => (hi M hm).1))
    intro r hr
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hj r hr).spatial ε hε] with i hi
    exact fun x hx => hi (M,x) ⟨hm,hx⟩

end
end PolymerGas.Pressure
