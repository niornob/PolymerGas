import PolymerGas.Thermal.FixedStep

/-! The local factors cancel. Exactly one copy of the spatial
multiplicity remains in the denominator of the purity. -/

namespace PolymerGas.Thermal
open Matrix Unitary
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (h : A.PosSemidef) (n : ℕ)

theorem trace_repeat {x y d f z e e' : ℂ} (n : ℕ)
    (hx : x = d * f^n * Complex.exp (z+e))
    (hy : y = d * f^(n+n) * Complex.exp (z+z+e')) :
    d*y = x^2 * Complex.exp (e'-(e+e)) := by
  rw [hx,hy,pow_add,mul_pow,← Complex.exp_nat_mul,mul_assoc ((d * f^n)^2),
    ← Complex.exp_add,show (↑(2:ℕ):ℂ) * (z+e) + (e'-(e+e)) = z+z+e' by push_cast; ring]
  ring

include h in
theorem powerTrace_coe : (powerTrace A n : ℂ) = trace (A^n) := by
  rw [powerTrace,spectral_trace h,Complex.ofReal_re]

include h in
theorem purity_expansion (hn : 0 < powerTrace A n) (d : ℝ) (f z e e' : ℂ)
    (hx : trace (A ^ n) = d * f^n * Complex.exp (z+e))
    (hy : trace (A ^ (n+n)) = d * f^(n+n) * Complex.exp (z+z+e')) :
    (↑(d * purityRatio A n) : ℂ) = Complex.exp (e'-(e+e)) := by
  have he := trace_repeat n hx hy
  rw [purityRatio,← mul_div_assoc,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    powerTrace_coe h,powerTrace_coe h,he]
  have ht : trace (A ^ n) ≠ 0 := by
    rw [← powerTrace_coe h]
    exact_mod_cast hn.ne'
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)

theorem purity_lower {y δ : ℝ} {e e' : ℂ} (hy : (y:ℂ) = Complex.exp (e'-(e+e)))
    (he : ‖e‖ ≤ δ) (he' : ‖e'‖ ≤ δ) (hd : δ ≤ 1/6) :
    1 ≤ 2*y ∧ |y - 1| ≤ 6*δ := by
  have hm : ‖e'-(e+e)‖ ≤ 3*δ := (norm_sub_le _ _).trans
    ((add_le_add he' ((norm_add_le e e).trans (add_le_add he he))).trans_eq (by ring))
  have ht : |y-1| ≤ 6*δ := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,hy]
    exact (Complex.norm_exp_sub_one_le (hm.trans (by linarith))).trans (by linarith)
  have hl : -(3*δ) ≤ (e'-(e+e)).re :=
    (neg_le_neg ((Complex.abs_re_le_norm _).trans hm)).trans (neg_abs_le _)
  have hp : y = Real.exp (e'-(e+e)).re := by
    have hh := congrArg norm hy
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ y by
      linarith [(abs_le.mp ht).1]),Complex.norm_exp] at hh
    exact hh
  exact ⟨by linarith [Real.add_one_le_exp (e'-(e+e)).re],ht⟩

end
end PolymerGas.Thermal
