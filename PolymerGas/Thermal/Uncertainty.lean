import PolymerGas.Thermal.WeylOverlap
import PolymerGas.Thermal.ProjectionSum
import PolymerGas.Thermal.Density
import PolymerGas.Pressure.TraceOrder

namespace PolymerGas.Thermal
open Matrix
open scoped Classical
noncomputable section

open Quantum Duality ZMod AddChar
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
    {U V : Matrix I I ℂ}
open scoped MatrixOrder ComplexOrder

theorem weyl_sum (hu : U ^ N = 1) (hv : V ^ N = 1) (hi : Uᴴ * U = 1) (hi' : Vᴴ * V = 1)
    (hw : U * V = stdAddChar (1 : ZMod N) • (V * U)) (j k : ZMod N) :
    spectral U j + spectral V k ≤ (1 + (Real.sqrt N)⁻¹) • (1 : Matrix I I ℂ) := by
  have hN := NeZero.pos N
  apply projection_sum_bound (a := (Real.sqrt N)⁻¹) (by positivity) (spectral_adjoint hu hi j)
    (spectral_adjoint hv hi' k) (spectral_idem hu j) (spectral_idem hv k)
  rw [weyl_overlap hu hw,← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg N)]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.coe_smul]

theorem trace_upper {A ρ : Matrix I I ℂ} {c : ℝ} (hρ : Density ρ)
    (ha : A ≤ c • (1 : Matrix I I ℂ)) : (trace (A * ρ)).re ≤ c := by
  have hh := Pressure.trace_pair_nonneg (Matrix.le_iff.mp ha) hρ.1
  rw [sub_mul,smul_mul_assoc,one_mul,trace_sub,trace_smul,hρ.2] at hh
  simpa using (Complex.nonneg_iff.mp hh).1

def outcomeProb (ρ U : Matrix I I ℂ) (j : ZMod N) := (trace (spectral U j * ρ)).re

theorem outcome_sum {ρ : Matrix I I ℂ} (hρ : Density ρ) (U : Matrix I I ℂ) (N : ℕ)
    [NeZero N] : ∑ j : ZMod N, outcomeProb ρ U j = 1 := by
  rw [show (∑ j : ZMod N, outcomeProb ρ U j) =
      (trace ((∑ j : ZMod N, spectral U j) * ρ)).re by
        rw [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]; rfl,
    spectral_total,one_mul,hρ.2,Complex.one_re]

theorem outcome_nonneg {ρ : Matrix I I ℂ} (hρ : Density ρ) (hu : U ^ N = 1)
    (hi : Uᴴ * U = 1) (j : ZMod N) : 0 ≤ outcomeProb ρ U j := by
  have hh := posSemidef_conjTranspose_mul_self (spectral U j)
  rw [spectral_adjoint hu hi,spectral_idem hu] at hh
  exact (Complex.nonneg_iff.mp (Pressure.trace_pair_nonneg hh hρ.1)).1

theorem outcome_uncertainty {ρ : Matrix I I ℂ} (hρ : Density ρ)
    (hu : U ^ N = 1) (hv : V ^ N = 1) (hi : Uᴴ * U = 1) (hi' : Vᴴ * V = 1)
    (hw : U * V = stdAddChar (1 : ZMod N) • (V * U)) (j k : ZMod N) :
    outcomeProb ρ U j + outcomeProb ρ V k ≤ 1 + (Real.sqrt N)⁻¹ := by
  have hh := trace_upper hρ (weyl_sum hu hv hi hi' hw j k)
  rw [add_mul,trace_add,Complex.add_re] at hh
  exact hh

end
end PolymerGas.Thermal
