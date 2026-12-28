import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A continuous pressure whose exponential is the trace inherits complex differentiability locally, even at a point on the principal cut. -/

namespace PolymerGas.Pressure
open Filter Topology
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem log_lift_at {F P : E → ℂ} {x : E} {v : ℂ} (hv : v ≠ 0)
    (hf : DifferentiableAt ℂ F x) (hp : ContinuousAt P x)
    (he : ∀ᶠ y in 𝓝 x, Complex.exp (v * P y) = F y) : DifferentiableAt ℂ P x := by
  let A := fun y => v * (P y - P x)
  have hc : ContinuousAt (fun y => (A y).im) x :=
    Complex.continuous_im.continuousAt.comp (continuousAt_const.mul (hp.sub continuousAt_const))
  have hs : ∀ᶠ y in 𝓝 x, (A y).im ∈ Set.Ioo (-Real.pi) Real.pi :=
    hc.eventually (isOpen_Ioo.mem_nhds (by simp [A,Real.pi_pos]))
  have h0 := he.self_of_nhds
  have hn : F x ≠ 0 := h0 ▸ Complex.exp_ne_zero _
  have hh : F x * (F x)⁻¹ ∈ Complex.slitPlane := by
    rw [mul_inv_cancel₀ hn]
    exact Complex.one_mem_slitPlane
  have hd := ((hf.mul_const (F x)⁻¹).clog hh).mul_const v⁻¹
  refine (hd.add_const (P x)).congr_of_eventuallyEq ?_
  filter_upwards [he,hs] with y hy hpi
  have hr : F y * (F x)⁻¹ = Complex.exp (A y) := by
    rw [← hy,← h0,show A y = v * P y - v * P x from mul_sub _ _ _,Complex.exp_sub,div_eq_mul_inv]
  change P y = Complex.log (F y * (F x)⁻¹) * v⁻¹ + P x
  rw [hr,Complex.log_exp hpi.1 hpi.2.le]
  unfold A
  rw [mul_comm v,mul_inv_cancel_right₀ hv,sub_add_cancel]

theorem log_lift_on {F P : E → ℂ} {U : Set E} {v : ℂ} (hv : v ≠ 0) (ho : IsOpen U)
    (hf : Differentiable ℂ F) (hp : ContinuousOn P U)
    (he : ∀ x ∈ U, Complex.exp (v * P x) = F x) : DifferentiableOn ℂ P U := by
  intro x hx
  exact (log_lift_at hv (hf x) (hp.continuousAt (ho.mem_nhds hx))
    (Filter.eventually_of_mem (ho.mem_nhds hx) he)).differentiableWithinAt

end
end PolymerGas.Pressure
