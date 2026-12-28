import PolymerGas.Thermal.PowerSpectrum

/-! Separate the common step from the number of factors. -/
namespace PolymerGas.Thermal
open Matrix Quantum Duality Pressure
open scoped ComplexOrder MatrixOrder Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s) (u : HermitianData X p) (t : ℝ)

def stepMatrix := symStep X p u.J u.K u.g u.f (t:ℂ)
def stepState (M : ℕ) := normalize (stepMatrix u t ^ M)

def powerTrace {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (M : ℕ) :=
  (trace (A ^ M)).re

def purityRatio {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (M : ℕ) :=
  powerTrace A (M+M) / powerTrace A M ^ 2

include P in
theorem step_psd : (stepMatrix u t).PosSemidef := by
  simpa [symPower,stepMatrix] using sym_psd P u t 1

theorem step_state (M : ℕ) [NeZero M] :
    symState X p u.J u.K u.g u.f (M*t) M = stepState u t M := by
  unfold symState symPower stepState stepMatrix
  rw [mul_div_cancel_left₀ _ (NeZero.ne (M:ℝ))]

include P in
theorem powerTrace_pos (ht : 0 ≤ t) (M : ℕ) [NeZero M] :
    0 < powerTrace (stepMatrix u t) M := by
  have he := (positive_transfer u P (show 0 ≤ M*t by positivity) M).1
  rw [powerTrace,stepMatrix,sym_trace]
  simpa [perturbedTrace,mul_div_cancel_left₀ _ (NeZero.ne (M:ℝ))] using he

theorem step_at_mesh (β : ℝ) (M : ℕ) :
    symState X p u.J u.K u.g u.f β M = stepState u (β/M) M := rfl

theorem purity_trace {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (h : A.PosSemidef) (M : ℕ) :
    (trace (normalize (A ^ M) ^ 2)).re = purityRatio A M := by
  rw [sq,normalize,smul_mul_assoc,mul_smul_comm,← pow_add,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,purityRatio,powerTrace,powerTrace,spectral_trace h,
    spectral_trace h]
  rw [← Complex.ofReal_inv,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re]
  ring

end
end PolymerGas.Thermal
