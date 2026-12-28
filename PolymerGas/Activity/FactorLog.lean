import PolymerGas.Activity.Normalization
import PolymerGas.Activity.SourceLog

/-! The logarithm of the normalization keeps the real energy and the two source sums separate. -/

namespace PolymerGas.Activity
open Gas Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (k M : ℕ) [NeZero M] (β : ℝ) {s : ℝ}
    (J : X.cell ((k:ℤ)+1) → ℝ) (K : X.cell ((k:ℤ)+1+1+1) → ℝ)
    (g f : X.cell ((k:ℤ)+1+1) → ZMod N → ℂ)

def energy := β * ((∑ a, J a) + ∑ c, K c)

def factorLog :=
  ((Real.log (Nat.card (Cohomology X ((k:ℤ)+1))) + energy X k β J K : ℝ) : ℂ) +
    (fieldLog M β g + fieldLog M β f)

theorem factor_exp (hb : 0 ≤ β) (hg : ∀ i, ∑ j, ‖g i j‖ ≤ s)
    (hf : ∀ i, ∑ j, ‖f i j‖ ≤ s) (hq : Real.exp ((β/M)*s) - 1 ≤ 1/2) :
    Complex.exp (factorLog X k M β J K g f) = factor X k M β J K g f := by
  have hh : (0 : ℝ) < Nat.card (Cohomology X ((k:ℤ)+1)) := by
    exact_mod_cast cohomology_pos X ((k:ℤ)+1)
  rw [factorLog,Complex.exp_add,source_product g f hb hg hf hq,
    Complex.ofReal_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hh,
    normalization, energy, Complex.ofReal_mul, Complex.ofReal_add,Complex.ofReal_natCast]

theorem trace_exp (hb : 0 ≤ β) (hg : ∀ i, ∑ j, ‖g i j‖ ≤ s)
    (hf : ∀ i, ∑ j, ‖f i j‖ ≤ s) (hq : Real.exp ((β/M)*s) - 1 ≤ 1/2)
    {u : ℂ} (hu : Complex.exp u = neutralGas X k M β J K g f) :
    Complex.exp (factorLog X k M β J K g f + u) = neutralTrace X k M β J K g f := by
  have he := factor_exp X k M β J K g f hb hg hf hq
  have hn := Complex.exp_ne_zero (factorLog X k M β J K g f)
  rw [he] at hn
  rw [Complex.exp_add,he,hu,gas_ratio,mul_div_cancel₀ _ hn]

omit [NeZero M] in
theorem field_zero {I : Type} [Fintype I] :
    fieldLog M β (fun _ : I => (0 : ZMod N → ℂ)) = 0 := by
  have hv : Vpar (↑(β/M : ℝ)) (0 : ZMod N → ℂ) = fun _ => 1 := by
    funext j
    simp [Vpar,modes]
  simp only [fieldLog,zeroMode,hv,coeff_one]
  simp [delta]

end
end PolymerGas.Activity
