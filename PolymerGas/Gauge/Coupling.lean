import PolymerGas.Gauge.Measure

/-! The finite joint law for gauge fields and open plaquettes.
The parameter t is βK. No primality hypothesis is needed here. -/
namespace PolymerGas.Gauge
open scoped Classical
noncomputable section

def openProb (t : ℝ) : ℝ := 1 - Real.exp (-t)

variable {N : ℕ} [NeZero N] (t : ℝ)

def localWeight (x : ZMod N) (b : Bool) : ℝ :=
  if b then (if x = 0 then openProb t else 0) else 1 - openProb t

theorem open_range (ht : 0 ≤ t) : 0 ≤ openProb t ∧ openProb t < 1 := by
  unfold openProb
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  · exact sub_lt_self _ (Real.exp_pos _)

omit [NeZero N] in
theorem local_total (x : ZMod N) : ∑ b, localWeight t x b =
    Real.exp (-t) * Real.exp (t * if x = 0 then 1 else 0) := by
  rw [Fintype.sum_bool]
  by_cases hx : x = 0 <;> simp [localWeight, hx, openProb, ← Real.exp_add]

variable (X : Cellular (ZMod N)) (p : ℕ)

abbrev OpenSet := X.cell (p+1+1) → Bool

def jointRaw (φ : X.Col (p+1)) (y : OpenSet X p) : ℝ :=
  ∏ c, localWeight t (X.d (p+1) φ c) (y c)

def normalizer := (∏ _c : X.cell (p+1+1), Real.exp (-t)) * Z X p (fun _ => 1) t

def jointLaw (φ : X.Col (p+1)) (y : OpenSet X p) : ℝ :=
  jointRaw t X p φ y / normalizer t X p

theorem normalizer_pos : 0 < normalizer t X p :=
  mul_pos (Finset.prod_pos fun _ _ => Real.exp_pos _) (Z_pos _ _ _ _)

theorem field_marginal (φ : X.Col (p+1)) :
    ∑ y, jointLaw t X p φ y = law X p (fun _ => 1) t φ := by
  have he : ∑ y, jointRaw t X p φ y =
      (∏ _c : X.cell (p+1+1), Real.exp (-t)) * weight X p (fun _ => 1) t (X.d (p+1) φ) := by
    unfold jointRaw
    rw [← Fintype.prod_sum (fun c => localWeight t (X.d (p+1) φ c))]
    simp only [local_total, weight, one_mul, Finset.mul_sum, Real.exp_sum,
      Finset.prod_mul_distrib]
  unfold jointLaw
  rw [← Finset.sum_div, he, normalizer, law]
  exact mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => (Real.exp_pos _).ne')

theorem joint_total : ∑ φ, ∑ y, jointLaw t X p φ y = 1 := by
  simp only [field_marginal, law_total]

theorem joint_nonneg (ht : 0 ≤ t) (φ : X.Col (p+1)) (y : OpenSet X p) :
    0 ≤ jointLaw t X p φ y := by
  apply div_nonneg _ (normalizer_pos _ _ _).le
  apply Finset.prod_nonneg
  intro i _
  unfold localWeight
  split
  · split
    · exact (open_range t ht).1
    · exact le_rfl
  · exact sub_nonneg.mpr (open_range t ht).2.le

theorem gauge_invariant (K : X.cell (p+1+1) → ℝ) (φ : X.Col (p+1)) (ψ : X.Col p) :
    law X p K t (φ + X.d p ψ) = law X p K t φ := by
  rw [law, map_add, Cellular.d_d, add_zero, law]

end
end PolymerGas.Gauge
