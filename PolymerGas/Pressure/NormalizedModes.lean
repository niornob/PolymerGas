import PolymerGas.Pressure.ModeContinuity

/-! The two source factors are continuous after normalization by the nonzero constant coefficient. -/

namespace PolymerGas.Pressure
open Activity Gas Quantum Cubical Cluster Filter
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I] {U : Set (Sources N I)} {τ r : ℝ}

theorem clock_ratio (ht : 0 ≤ τ) (hq : Real.exp (τ*r)-1 ≤ 1/2)
    (hs : ∀ s ∈ U, ∀ b, ∑ j, ‖clockSource s b j‖ ≤ r) (b : I) (j : ZMod N) :
    ContinuousOn (fun s => electric (Vpar τ (clockSource s b)) j) U :=
  ratio_continuous (U := U) Sum.inr τ b ht hq (fun s hv => hs s hv b) j

theorem shift_ratio (ht : 0 ≤ τ) (hq : Real.exp (τ*r)-1 ≤ 1/2)
    (hs : ∀ s ∈ U, ∀ b, ∑ j, ‖shiftSource s b j‖ ≤ r) (p : ℕ) (b : I) (j : ZMod N) :
    ContinuousOn (fun s => magnetic (Wperp p τ (shiftSource s b)) j) U := by
  simp only [magnetic,Wperp_coeff,mul_zero,coeff_ratio]
  exact ratio_continuous (U := U) Sum.inl τ b ht hq (fun s hv => hs s hv b) _

end
end PolymerGas.Pressure
