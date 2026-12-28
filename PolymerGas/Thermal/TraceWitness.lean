import PolymerGas.Thermal.Density
import PolymerGas.Pressure.TraceOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

namespace PolymerGas.Thermal
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem trace_positive_part (D : Matrix I I ℂ) (hD : Dᴴ = D) (htraceD : D.trace = 0) :
    (D⁺.trace).re = traceNorm D / 2 := by
  have hparts : D⁺ - D⁻ = D := CFC.posPart_sub_negPart D hD
  have habs : D⁺ + D⁻ = CFC.abs D := CFC.posPart_add_negPart D hD
  have hdiff : (D⁺.trace).re - (D⁻.trace).re = 0 := by
    calc
      _ = (D⁺.trace - D⁻.trace).re := by rw [Complex.sub_re]
      _ = D.trace.re := by rw [← trace_sub, hparts]
      _ = 0 := by simp [htraceD]
  have hsum : (D⁺.trace).re + (D⁻.trace).re = (CFC.abs D).trace.re := by
    calc
      _ = (D⁺.trace + D⁻.trace).re := by rw [Complex.add_re]
      _ = (CFC.abs D).trace.re := by rw [← trace_add, habs]
  unfold traceNorm
  linarith

theorem trace_witness {ρ σ Q : Matrix I I ℂ}
    (hρ : Density ρ) (hσ : Density σ) (hq : Qᴴ = Q) (hi : Q * Q = Q) :
    (trace (Q * ρ)).re - (trace (Q * σ)).re ≤ traceNorm (ρ - σ) / 2 := by
  let D := ρ - σ
  have hD : Dᴴ = D := by
    rw [conjTranspose_sub, hρ.1.isHermitian, hσ.1.isHermitian]
  have hQ : Q.PosSemidef := by
    have hh := Matrix.PosSemidef.one.mul_mul_conjTranspose_same Q
    simpa [hq, hi] using hh
  have hp : D⁺.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg D)
  have hn : D⁻.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg D)
  have hpn := Pressure.trace_pair_nonneg hQ hn
  have htraceD : D.trace = 0 := by simp [D, hρ.2, hσ.2]
  have hparts : D⁺ - D⁻ = D := CFC.posPart_sub_negPart D hD
  have hparttrace := trace_positive_part D hD htraceD
  have hcompl : (1 - Q).PosSemidef := by
    have hh := Matrix.PosSemidef.one.mul_mul_conjTranspose_same (1 - Q)
    have hid : (1 - Q) * 1 * (1 - Q)ᴴ = 1 - Q := by
      rw [mul_one, conjTranspose_sub, conjTranspose_one, hq]
      simp [sub_mul, mul_sub, hi]
    rw [← hid]
    exact hh
  have hbound : (trace (Q * D)).re ≤ (D⁺.trace).re := by
    have hsplit : (trace (Q * D)).re = (trace (Q * D⁺)).re - (trace (Q * D⁻)).re := by
      calc
        _ = (trace (Q * (D⁺ - D⁻))).re := by rw [hparts]
        _ = _ := by rw [mul_sub, trace_sub, Complex.sub_re]
    rw [hsplit]
    have hpos : 0 ≤ (trace (Q * D⁻)).re := (Complex.nonneg_iff.mp hpn).1
    have hrest := Pressure.trace_pair_nonneg hcompl hp
    have hsum : (trace (Q * D⁺)).re + (trace ((1 - Q) * D⁺)).re = (D⁺.trace).re := by
      calc
        _ = (trace (Q * D⁺ + (1 - Q) * D⁺)).re := by rw [trace_add, Complex.add_re]
        _ = (D⁺.trace).re := by
          congr 1
          rw [← add_mul]
          simp
    have hrestpos : 0 ≤ (trace ((1 - Q) * D⁺)).re := (Complex.nonneg_iff.mp hrest).1
    linarith
  calc
    (trace (Q * ρ)).re - (trace (Q * σ)).re = (trace (Q * D)).re := by
      simp [D, mul_sub, trace_sub, Complex.sub_re]
    _ ≤ (D⁺.trace).re := hbound
    _ = traceNorm D / 2 := hparttrace
    _ = traceNorm (ρ - σ) / 2 := by rfl

end
end PolymerGas.Thermal
