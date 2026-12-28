import PolymerGas.Thermal.FixedStep
import PolymerGas.Thermal.PowerWeights
import PolymerGas.Thermal.EventOrder

namespace PolymerGas.Thermal
open Matrix Unitary
open scoped ComplexOrder MatrixOrder Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (h : A.PosSemidef) (n : ℕ)

variable [Nonempty I]

omit [Nonempty I] in
theorem trace_moment :
    powerTrace A n = spectralSum h.1.eigenvalues n := by
  rw [powerTrace,spectral_trace h,Complex.ofReal_re]

include h in
theorem power_domination (m : ℕ) (hle : n ≤ m) (hn : 0 < powerTrace A n)
    (hm : 0 < powerTrace A m) {c : ℝ} (hc : 0 ≤ c)
    (hp : 1 ≤ c * purityRatio A n) :
    (c • normalize (A ^ n) - normalize (A ^ m)).PosSemidef := by
  rw [spectral_normalize h,spectral_normalize h]
  apply spectral_scale
  intro i
  rw [purityRatio,trace_moment h,trace_moment h] at hp
  rw [trace_moment h] at hn hm
  have hx : 0 ≤ h.1.eigenvalues i ^ m / spectralSum h.1.eigenvalues m :=
    div_nonneg (pow_nonneg (h.eigenvalues_nonneg _) m) hm.le
  refine (le_mul_of_one_le_left hx hp).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_weights h.1.eigenvalues h.eigenvalues_nonneg hn hm hle i) hc

open Quantum Duality Pressure

variable {N : ℕ} [NeZero N] {X Y : Cellular (ZMod N)} {p s : ℕ}
    (P : SpatialPair X Y p s) (u : HermitianData X p) (t : ℝ)

include P in
theorem long_comparison (E : Set (X.Col p × X.Col (p+1+1))) (ht : 0 ≤ t)
    {n m : ℕ} [NeZero n] [NeZero m] (hle : n ≤ m) {c : ℝ} (hc : 0 ≤ c)
    (hp : 1 ≤ c * purityRatio (stepMatrix u t) n) :
    probability X p E (stepState u t m) ≤ c * probability X p E (stepState u t n) :=
  probability_domination P E (power_domination (step_psd P u t) n m hle
    (powerTrace_pos P u t ht n) (powerTrace_pos P u t ht m) hc hp)

end
end PolymerGas.Thermal
