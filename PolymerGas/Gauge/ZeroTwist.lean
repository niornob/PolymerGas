import PolymerGas.Quantum.Twists

namespace PolymerGas.Gauge

open Matrix ZMod AddChar
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] {X : Cellular (ZMod N)} (p : ℕ) (τ : ℂ)
  (J : X.cell p → ℂ)

theorem electric_zero : Quantum.Ue X p τ J 0 = 1 := by
  apply Matrix.ext
  intro s t
  have hw (j : X.Col (p+1)) :
      Quantum.Ue X p τ J 0 *ᵥ Quantum.wave j = (1 : ℂ) • Quantum.wave j := by
    rw [Quantum.Ue]
    rw [Quantum.twists_eigen (Quantum.star X p) (Quantum.wave j) τ J
      (fun a => (-1 : ZMod N) ^ (p+1) * X.boundary p j a) 0]
    · have hfac (a : X.cell p) :
          Quantum.Wpar τ (J a) (((-1 : ZMod N) ^ (p+1) * X.boundary p j a)) ≠ 0 := by
        rw [Quantum.Wpar_eq_lambda]
        by_cases h : ((-1 : ZMod N) ^ (p+1) * X.boundary p j a) = 0
        · simp [Quantum.delta, h, Complex.exp_ne_zero]
        · simp [Quantum.delta, h]
      simp only [Pi.zero_apply, add_zero]
      simp [hfac, one_smul]
    · intro a
      exact Quantum.star_wave X p a j
  rw [Quantum.wave_kernel _ _ hw]
  simp_rw [one_mul]
  rw [Quantum.wave_delta]
  simp [Matrix.one_apply, sub_eq_zero, eq_comm]

end
end PolymerGas.Gauge
