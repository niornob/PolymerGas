import PolymerGas.Gauge.RandomCluster

/-! Conditional and joint Wilson averages. The chosen cochain label can
depend on the open set, but does not depend on the sampled field. -/
namespace PolymerGas.Gauge
open Matrix ZMod Quantum Duality
open scoped Classical
noncomputable section

variable {N : ℕ} [NeZero N] (t : ℝ) (X : Cellular (ZMod N)) (p : ℕ)

def fills (z : X.Col (p+1)) (y : OpenSet X p) : Prop :=
  z ∈ LinearMap.range (openBoundary X p y)

def phase (φ z : X.Col (p+1)) : ℂ := stdAddChar (φ ⬝ᵥ z)

def conditionalMean (y : OpenSet X p) (z : X.Col (p+1)) :=
  (∑ φ : ↥(flat X p y), phase X p φ.val z) / (Nat.card (flat X p y) : ℂ)

theorem conditional_wilson (y : OpenSet X p) (z : X.Col (p+1)) :
    conditionalMean X p y z = if fills X p z y then 1 else 0 :=
  conditional_character X p y z

theorem conditional_zero (y : OpenSet X p) (z : X.Col (p+1))
    (hz : z ∉ LinearMap.range (X.boundary (p+1))) : conditionalMean X p y z = 0 := by
  rw [conditional_wilson, if_neg]
  rintro ⟨v,rfl⟩
  exact hz ⟨_,extend_boundary X p y v⟩

theorem joint_phase (y : OpenSet X p) (z : X.Col (p+1)) :
    (∑ φ, (jointLaw t X p φ y : ℂ) * phase X p φ z) =
      (openLaw t X p y : ℂ) * conditionalMean X p y z := by
  let f := fun φ => (jointLaw t X p φ y : ℂ) * phase X p φ z
  have he (φ : X.Col (p+1)) : f φ = if φ ∈ flat X p y then f φ else 0 := by
    split
    · rfl
    · next h => simp [f, jointLaw, raw_flat, h]
  change ∑ φ, f φ = _
  conv_lhs => arg 2; ext φ; rw [he]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun φ => φ ∈ flat X p y) (by simp),
    conditionalMean, ← mul_div_assoc, ← div_mul_eq_mul_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro φ _
  simp only [f, cocycle_uniform t X p y φ.val φ.property, Complex.ofReal_div,
    Complex.ofReal_natCast]

def adaptiveMean (z : OpenSet X p → X.Col (p+1)) : ℂ :=
  ∑ φ, ∑ y, (jointLaw t X p φ y : ℂ) * phase X p φ (z y)

theorem adaptive_mean (z : OpenSet X p → X.Col (p+1)) :
    adaptiveMean t X p z =
      (event (openLaw t X p) (fun y => fills X p (z y) y) : ℂ) := by
  rw [adaptiveMean, Finset.sum_comm, event, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [joint_phase, conditional_wilson]
  split <;> simp

theorem fixed_mean (z : X.Col (p+1)) :
    (∑ φ, (law X p (fun _ => 1) t φ : ℂ) * phase X p φ z) =
      (event (openLaw t X p) (fills X p z) : ℂ) := by
  rw [← adaptive_mean t X p (fun _ => z)]
  simp only [adaptiveMean, ← Finset.sum_mul, ← Complex.ofReal_sum, field_marginal]

theorem uniform_law (β k : ℝ) :
    law X p (fun _ => k) β = law X p (fun _ => 1) (β*k) := by
  funext φ
  simp only [law, weight, Z, one_mul, ← Finset.mul_sum, mul_assoc]

theorem wilson_reading (β k : ℝ) (J : X.cell p → ℝ) (z : X.Col (p+1)) :
    reading β (H X p J (fun _ => k)) (wilson X p z) =
      (event (openLaw (β*k) X p) (fills X p z) : ℂ) := by
  rw [← fixed_mean, ← uniform_law, reading, Matrix.trace, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro φ _
  rw [wilson, clock, diag_apply, diagonal_mul, mul_div_assoc, spatial_measure, mul_comm]
  rfl

theorem phase_pair (φ u v : X.Col (p+1)) :
    phase X p φ u * phase X p φ (-v) = phase X p φ (u-v) := by
  rw [sub_eq_add_neg, phase, phase, phase, dotProduct_add, AddChar.map_add_eq_mul]

theorem pair_reading (β k : ℝ) (J : X.cell p → ℝ) (u v : X.Col (p+1)) :
    reading β (H X p J (fun _ => k)) (wilson X p u * wilson X p (-v)) =
      (event (openLaw (β*k) X p) (fills X p (u-v)) : ℂ) := by
  rw [← wilson_reading X p β k J (u-v), sub_eq_add_neg]
  simp only [wilson, clock_add]

end
end PolymerGas.Gauge
