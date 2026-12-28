import PolymerGas.Gauge.ShiftedEnergy
import PolymerGas.Gauge.Events
import PolymerGas.Trace.Background

/-! The decorated trace with just a magnetic background, at arbitrary M. -/
namespace PolymerGas.Gauge
open Matrix Quantum
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (X : Cellular (ZMod N)) (p M : ℕ) [NeZero M]
    (J : X.cell p → ℝ) (β k : ℝ) (ξ : X.Col (p+1+1))

def twistTrace :=
  trace (twistedStep X p (fun a => J a) (fun _ => k) ξ ((β : ℂ) / M) ^ M)

theorem decorated_trace (Y : Dual X) (ρ : Y.Col (p+1+1)) :
    let τ : ℂ := β / (M : ℂ)
    let K : X.cell (p+1+1) → ℂ := fun _ => k
    let j : X.cell p → ℂ := fun a => J a
    let B := Um X p τ K (Y.vartheta (p+1+1) ρ)
    let A := Ue X p τ j 0
    let Z₀ := NormedSpace.exp ((-τ) • Hz X p K 0)
    let F := NormedSpace.exp ((-τ) • Hx X p j 0)
    trace (wilson X p 0 * B * Z₀ * thooft p Y 0 * A * F * (B * Z₀ * A * F) ^ (M-1)) =
      twistTrace X p M J β k (Y.vartheta (p+1+1) ρ) := by
  intro τ K j B A Z₀ F
  rw [wilson, clock_zero, thooft, map_zero, smul_zero, shift_zero, one_mul, mul_one,
    ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne M))]
  rfl

theorem twist_trace_factor :
    twistTrace X p M J β k ξ =
      (shiftedZ (β*k) X p ξ : ℂ) * electricFactor X p (fun a => J a) β := by
  rw [twistTrace, shifted_power, Matrix.trace, shiftedZ, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro φ _
  rw [diag_apply, twisted_diagonal]
  simp only [weight, shiftedScore, delta, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_sum, Pi.add_apply, one_mul, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, ← Finset.mul_sum, mul_assoc]

theorem trace_ratio :
    twistTrace X p M J β k ξ / twistTrace X p M J β k 0 =
      (ratio (β*k) X p ξ : ℂ) := by
  rw [twist_trace_factor, twist_trace_factor, mul_div_mul_right _ _ (electric_ne X p J β),
    ratio, Complex.ofReal_div]
  simp only [shiftedZ, Z, add_zero]

end
end PolymerGas.Gauge
