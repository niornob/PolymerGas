import PolymerGas.Pressure.NegMode
import PolymerGas.Pressure.RealSlice
import PolymerGas.Pressure.PullSources
import PolymerGas.Pressure.FullModes

namespace PolymerGas.Pressure
open Filter Topology Metric Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I]

def reflectModes (N : ℕ) := Equiv.sumCongr (negMode N) (negMode N)

def reflect (x : Sources N I) : Sources N I :=
  fun i => WithLp.toLp 1 (fun j => starRingEnd ℂ (x i (reflectModes N j)))

omit [NeZero N] [Fintype I] in
theorem reflect_twice (x : Sources N I) : reflect (reflect x) = x := by
  funext i
  apply WithLp.ofLp_injective 1
  funext j
  cases j <;> simp [reflect,reflectModes,negMode_twice]

theorem reflect_norm (x : Sources N I) : ‖reflect x‖ = ‖x‖ := by
  have he (y : Sources N I) : ‖reflect y‖ ≤ ‖y‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    apply le_trans _ (norm_le_pi_norm y i)
    simp only [PiLp.norm_eq_sum (by simp : 0 < (1 : ENNReal).toReal)]
    simpa [reflect] using ((reflectModes N).sum_comp (fun j => ‖y i j‖)).le
  exact le_antisymm (he x) (by simpa only [reflect_twice] using he (reflect x))

omit [Fintype I] in
theorem reflect_add (x y : Sources N I) : reflect (x+y) = reflect x + reflect y := by
  funext i
  apply WithLp.ofLp_injective 1
  funext j
  exact map_add (starRingEnd ℂ) _ _

omit [NeZero N] [Fintype I] in
theorem reflect_smul (c : ℂ) (x : Sources N I) :
    reflect (c • x) = starRingEnd ℂ c • reflect x := by
  funext i
  apply WithLp.ofLp_injective 1
  funext j
  exact map_mul (starRingEnd ℂ) c _

theorem source_slice : RealSlice (fun x : Sources N I => reflect x = x) :=
  realSlice_of_involution reflect reflect_add reflect_smul reflect_twice fun x => (reflect_norm x).le

omit [NeZero N] [Fintype I] in
theorem reflect_read (x : Sources N I) (i : I) (j : ZMod N) :
    shiftSource (reflect x) i j = starRingEnd ℂ (shiftSource x i (-j)) ∧
    clockSource (reflect x) i j = starRingEnd ℂ (clockSource x i (-j)) := by
  by_cases hj : j = 0
  · simp [hj,shiftSource,clockSource,read_zero]
  · simp [shiftSource,clockSource,readMode,reflect,reflectModes,negMode,hj]

omit [NeZero N] [Fintype I] in
theorem hermitian_modes {x : Sources N I} (hx : reflect x = x) (i : I) (j : ZMod N) :
    starRingEnd ℂ (shiftSource x i j) = shiftSource x i (-j) ∧
    starRingEnd ℂ (clockSource x i j) = clockSource x i (-j) := by
  have h := reflect_read x i (-j)
  rw [hx,neg_neg] at h
  exact ⟨h.1.symm,h.2.symm⟩

theorem slice_connected (R : ℝ) :
    IsPreconnected {x : Sources N I | x ∈ closedBall 0 R ∧ reflect x = x} := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb hab
  refine ⟨convex_closedBall _ _ hx.1 hy.1 ha hb hab,?_⟩
  rw [← Complex.coe_smul,← Complex.coe_smul b,reflect_add,reflect_smul,reflect_smul,
    Complex.conj_ofReal,Complex.conj_ofReal,hx.2,hy.2]

omit [Fintype I] in
theorem reflect_zero : reflect (0 : Sources N I) = 0 := by
  simpa using reflect_smul (0 : ℂ) (0 : Sources N I)

end
end PolymerGas.Pressure
