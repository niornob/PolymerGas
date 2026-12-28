import PolymerGas.Gauge.Wilson

/-! The relative Wilson phase detects equality by Fourier averaging. -/
namespace PolymerGas.Gauge
open Matrix ZMod Quantum Duality
open scoped Classical
noncomputable section

variable {N : ℕ} [Fact N.Prime] (t : ℝ) (X : Cellular (ZMod N)) (p : ℕ)
    (u v : X.Col (p+1))

theorem fills_multiple (z : X.Col (p+1)) (y : OpenSet X p) (x : ZMod N) (hx : x ≠ 0) :
    fills X p (x • z) y ↔ fills X p z y := by
  unfold fills
  constructor
  · intro h
    simpa only [smul_smul, inv_mul_cancel₀ hx, one_smul] using
      (LinearMap.range (openBoundary X p y)).smul_mem x⁻¹ h
  · exact (LinearMap.range (openBoundary X p y)).smul_mem x

theorem phase_test (φ : X.Col (p+1)) :
    (N : ℂ)⁻¹ * ∑ x : ZMod N, phase X p φ (x • (u-v)) =
      if phase X p φ u = phase X p φ v then 1 else 0 := by
  have he (x : ZMod N) : φ ⬝ᵥ x • (u-v) = (φ ⬝ᵥ (u-v)) * x := by
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
  simp only [phase, he, Fourier.delta, injective_stdAddChar.eq_iff, dotProduct_sub, sub_eq_zero]

def agreement := event (law X p (fun _ => 1) t)
  (fun φ => phase X p φ u = phase X p φ v)

theorem agreement_average :
    (agreement t X p u v : ℂ) =
      (N : ℂ)⁻¹ * ∑ x : ZMod N,
        (event (openLaw t X p) (fills X p (x • (u-v))) : ℂ) := by
  simp_rw [← fixed_mean]
  rw [agreement, event, Complex.ofReal_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro φ _
  rw [← Finset.mul_sum, mul_left_comm, phase_test]
  split <;> simp

theorem agreement_value :
    agreement t X p u v =
      (N : ℝ)⁻¹ + (1 - (N : ℝ)⁻¹) * event (openLaw t X p) (fills X p (u-v)) := by
  let a := event (openLaw t X p) (fills X p (u-v))
  have he (x : ZMod N) : event (openLaw t X p) (fills X p (x • (u-v))) =
      a + if x = 0 then 1-a else 0 := by
    by_cases h : x = 0
    · subst x
      simp [event, fills, open_total]
    · have h' : fills X p (x • (u-v)) = fills X p (u-v) :=
        funext fun y => propext (fills_multiple X p _ y x h)
      rw [h', if_neg h, add_zero]
  apply Complex.ofReal_injective
  rw [agreement_average, ← Complex.ofReal_sum]
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change _ = ((↑((N : ℝ)⁻¹ + (1 - (N : ℝ)⁻¹) * a)) : ℂ)
  push_cast
  have hn := NeZero.ne (N : ℂ)
  field_simp
  ring

theorem fixed_agreement (β k : ℝ) (J : X.cell p → ℝ) :
    (agreement (β*k) X p u v : ℂ) =
      (N : ℂ)⁻¹ + (1 - (N : ℂ)⁻¹) *
        reading β (H X p J (fun _ => k)) (wilson X p u * wilson X p (-v)) := by
  rw [agreement_value, pair_reading]
  push_cast
  rfl

end
end PolymerGas.Gauge
