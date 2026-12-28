import PolymerGas.Percolation.Prefix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace PolymerGas.Percolation
noncomputable section

def expWeights {I : Type} (c t : I → ℝ) (u : ℝ) (i : I) : ℝ :=
  Real.exp (u * t i) * c i

theorem expMean_deriv {I : Type} [Fintype I] [Nonempty I]
    (c t f : I → ℝ) (hc : ∀ i, 0 < c i) (u : ℝ) :
    HasDerivAt (fun v => mean (expWeights c t v) f)
      (mean (expWeights c t u) (fun i => t i * f i) -
        mean (expWeights c t u) t * mean (expWeights c t u) f) u := by
  let A : ℝ → ℝ := fun v => ∑ i, Real.exp (v * t i) * c i * f i
  let B : ℝ → ℝ := fun v => ∑ i, Real.exp (v * t i) * c i
  have hlin (i : I) : HasDerivAt (fun v : ℝ => v * t i) (t i) u := by
    simpa using (hasDerivAt_id u).mul_const (t i)
  have hA : HasDerivAt A (∑ i, Real.exp (u * t i) * c i * (t i * f i)) u := by
    convert (HasDerivAt.sum (u := Finset.univ) (fun i hi =>
      (((Real.hasDerivAt_exp (u * t i)).comp u (hlin i)).mul_const (c i * f i)))) using 1
    · ext v
      simp [A, mul_assoc, mul_left_comm]
    ·
      apply Finset.sum_congr rfl
      intro i hi
      ring
  have hB : HasDerivAt B (∑ i, Real.exp (u * t i) * c i * t i) u := by
    convert (HasDerivAt.sum (u := Finset.univ) (fun i hi =>
      (((Real.hasDerivAt_exp (u * t i)).comp u (hlin i)).mul_const (c i)))) using 1
    · ext v
      simp [B]
    ·
      apply Finset.sum_congr rfl
      intro i hi
      ring
  have hB0 : B u ≠ 0 := by
    have hpos : 0 < ∑ i, expWeights c t u i :=
      total_pos (fun i => mul_pos (Real.exp_pos _) (hc i))
    simpa [B, expWeights, mul_assoc] using hpos.ne'
  have hq := hA.div hB hB0
  convert hq using 1
  · simp [A, B, mean, expWeights, div_eq_mul_inv, mul_assoc]
    field_simp

end
end PolymerGas.Percolation
