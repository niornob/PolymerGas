import PolymerGas.Thermal.FixedStep
import PolymerGas.Thermal.PinProbability

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]

theorem pin_ratio {z z₀ r r₀ x d : ℝ} (hz : 0 < z) (hd : 0 < d)
    (hz' : z ≤ Real.exp x * z₀) (hr : Real.exp (-x) * r₀ ≤ r) (he : d*r₀ = z₀) :
    Real.exp (-(2*x)) / d ≤ r/z := by
  rw [div_le_div_iff₀ hd hz]
  calc
    _ ≤ Real.exp (-(2*x)) * (Real.exp x * z₀) :=
      mul_le_mul_of_nonneg_left hz' (Real.exp_pos _).le
    _ = (Real.exp (-x) * r₀) * d := by
      rw [← mul_assoc,← Real.exp_add,show -(2*x)+x = -x by ring,← he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hr hd.le

omit [DecidableEq I] in
theorem real_trace_ratio (Q : Matrix I I ℂ) {A : Matrix I I ℂ} (h : A.PosSemidef) :
    (trace (Q * normalize A)).re = (trace (Q * A)).re / (trace A).re := by
  have ht : (↑(trace A).re : ℂ) = trace A := by
    apply Complex.ext
    · simp
    · exact (Complex.nonneg_iff.mp h.trace_nonneg).2
  rw [normalize,mul_smul_comm,trace_smul,smul_eq_mul]
  conv_lhs => rw [← ht,← Complex.ofReal_inv,Complex.re_ofReal_mul]
  rw [div_eq_inv_mul]

theorem pin_trace_real {N : ℕ} [NeZero N] (U : Finset I)
    (v : (U → ZMod N) → ℂ) (hv : star v ⬝ᵥ v = 1) (T : Quantum.Op N {i // i ∉ U}) :
    (N:ℝ)^U.card * (trace (localPin (quditSplit N U) v * outsideLift (quditSplit N U) T)).re =
      (trace (outsideLift (quditSplit N U) T)).re := by
  have ht := congrArg Complex.re (pin_factor U v hv T)
  rwa [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.re_ofReal_mul] at ht

end
end PolymerGas.Thermal
