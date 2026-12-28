import PolymerGas.Thermal.PositiveTest

namespace PolymerGas.Thermal
open Matrix
open scoped Classical Kronecker
noncomputable section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Matrix I I ℂ}

theorem trace_attained (hρ : Density ρ) (hσ : Density σ) :
    ∃ Q : Matrix I I ℂ, Qᴴ = Q ∧ Q * Q = Q ∧
      (trace (Q * ρ)).re - (trace (Q * σ)).re = traceNorm (ρ - σ) / 2 := by
  have hd : (ρ - σ)ᴴ = ρ - σ := by rw [conjTranspose_sub,hρ.1.1.eq,hσ.1.1.eq]
  obtain ⟨Q,hq,hi,he⟩ := positive_test _ hd
  refine ⟨Q,hq,hi,?_⟩
  rw [← Complex.sub_re,← trace_sub,← mul_sub,he]
  exact trace_positive_part _ hd (by rw [trace_sub,hρ.2,hσ.2,sub_self])

theorem trace_ceiling (hρ : Density ρ) (hσ : Density σ) :
    traceNorm (ρ - σ) / 2 ≤ 1 := by
  obtain ⟨Q,hq,hi,he⟩ := trace_attained hρ hσ
  have h0 := posSemidef_conjTranspose_mul_self Q
  rw [hq,hi] at h0
  have h1 := posSemidef_conjTranspose_mul_self (1-Q)
  rw [conjTranspose_sub,conjTranspose_one,hq,sub_mul,one_mul,mul_sub,mul_one,hi,
    sub_self,sub_zero] at h1
  have hp := (Complex.nonneg_iff.mp (Pressure.trace_pair_nonneg h1 hρ.1)).1
  rw [sub_mul,one_mul,trace_sub,hρ.2,Complex.sub_re,Complex.one_re] at hp
  have hn := (Complex.nonneg_iff.mp (Pressure.trace_pair_nonneg h0 hσ.1)).1
  linarith

end
end PolymerGas.Thermal
